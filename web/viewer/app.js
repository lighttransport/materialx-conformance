/* Kernel error explorer: WASM grid evaluation + canvas 2D/3D visualisation. */
(function () {
  'use strict';
  var heat = document.getElementById('heat');
  var surf = document.getElementById('surf');
  var etaSel = document.getElementById('eta');
  var muSel = document.getElementById('mu');
  var muVal = document.getElementById('muVal');
  var metricSel = document.getElementById('metric');
  var nSel = document.getElementById('n');
  var domainSel = document.getElementById('domain');
  var heatAxis = document.getElementById('heatAxis');
  var probeCv = document.getElementById('probe');
  var logSel = document.getElementById('log');
  var statsEl = document.getElementById('stats');
  var metricDoc = document.getElementById('metricDoc');
  var analysisEl = document.getElementById('analysis');
  var METRIC_DOC = {
    err_legacy: {
      name: 'legacy: |W32 − Wexact|',
      body: 'Absolute error of the direct binary32 chain (direct Fresnel sqrt/cancellation, '
          + '(sqrt−1) Smith Lambda, float dot products) against a binary64 evaluation of the '
          + 'same exact denotation. Small at benign dyadic directions; spikes inside the '
          + 'one-ulp critical-angle sliver. This is a realized error, not a bound.'
    },
    err_cert: {
      name: 'certified: |W32 − Wexact|',
      body: 'Absolute error of the EXT-001 piecewise surrogate kernel against the same '
          + 'reference. Larger than legacy at benign directions (approximation cost), but '
          + 'bounded per piece and flat across most of the domain; it rises only inside '
          + 'the sliver where the input c cannot resolve Delta.'
    },
    env_legacy: {
      name: 'legacy factorwise error envelope',
      body: 'The conservative UPPER BOUND used by the old proof attempt: '
          + 'u·(1/c² + 1/Delta + 4/alpha²), capped at 1e4 for display. It is a bound, '
          + 'not a realized error: it diverges at grazing view, near TIR and at low '
          + 'roughness, and cannot be integrated against the visible-normal measure. '
          + 'This divergence is exactly why the herr hypothesis remained unproved.'
    },
    env_cert: {
      name: 'certified uniform bound (per piece)',
      body: 'The proved per-piece surrogate budget (measured worst 1.67e-4 full scale, '
          + 'plus a few rounding ulps), shown as a constant field. It does not grow near '
          + 'grazing or TIR; the sum of all piece errors plus one final rounding is '
          + '~1.05e-3, inside the 1.5e-3 energy reserve.'
    },
    ratio: {
      name: 'ratio: legacy / certified error',
      body: 'Per cell: err_legacy / err_cert. Diverging color scale: deep blackish blue at '
          + 'ratio 1 (equal error), greenish cyan when ratio < 1 (surrogate worse), '
          + 'orange/red when ratio > 1 (direct chain worse). The log scale puts 1 at the '
          + 'midpoint, so the color tells you which side is worse without reading numbers. '
          + 'IMPORTANT: this ratio is only a LOCAL diagnostic — it is not a certificate '
          + 'and not an upper bound. The certificate compares the ENVELOPES and the '
          + 'integrated albedo error (env_legacy vs env_cert), where legacy has no finite '
          + 'uniform bound and certified does. A ratio >> 1 at benign directions is '
          + 'expected: the surrogate trades benign-point accuracy for a uniform guarantee. '
          + 'Cells where both errors are below 1e-12 are neutral (ratio 1); extreme ratios '
          + 'are clipped at 1e6 for display only.'
    }
  };
  var legend = document.getElementById('legend');
  var tick0 = document.getElementById('tick0');
  var tick1 = document.getElementById('tick1');
  var tick2 = document.getElementById('tick2');

  var yaw = -0.7, pitch = 0.75, zoom = 1.0;
  var data = null, gridN = 64, field = null, scale = { lo: 0, hi: 1 };

  function array(ptr, n) {
    var h = Module.HEAPF32, o = ptr >> 2;
    return h.subarray(o, o + n * n);
  }

  function compute() {
    if (!Module || !Module._grid_eval) return;
    gridN = parseInt(nSel.value, 10);
    var eta = parseFloat(etaSel.value);
    if (domainSel.value === 'zoom') {
      Module._grid_eval_zoom(eta, parseFloat(muSel.value), gridN);
      heatAxis.textContent = eta > 1
        ? 'x: c = c_crit + 10^(-8..-1.8), log-spaced (critical-angle zoom)   y: roughness α'
        : 'x: c log-spaced 1e-4 → 1 (grazing zoom)   y: roughness α';
    } else if (domainSel.value === 'log') {
      Module._grid_eval_log(eta, parseFloat(muSel.value), gridN);
      heatAxis.textContent = eta > 1
        ? 'x: log c from 1/64 → c_crit (left half), then c_crit + Δ, Δ = 1e-8..6e-2 (right half)'
        : 'x: log c from 1e-4 → 1 (full grazing range)   y: roughness α';
    } else {
      Module._grid_eval(eta, parseFloat(muSel.value), gridN);
      heatAxis.textContent = 'x: microfacet cosine c (1/64 → 1)   y: roughness α (1/16 → 1)';
    }
    var legacy = array(Module._err_legacy_ptr(), gridN);
    var cert = array(Module._err_cert_ptr(), gridN);
    var ratio = new Float32Array(legacy.length);
    for (var i = 0; i < ratio.length; ++i) {
      if (legacy[i] < 1e-12 && cert[i] < 1e-12) ratio[i] = 1;  /* both negligible: neutral */
      else ratio[i] = Math.min(1e6, legacy[i] / Math.max(cert[i], 1e-30));
    }
    data = {
      err_legacy: legacy,
      err_cert: cert,
      env_legacy: array(Module._env_legacy_ptr(), gridN),
      env_cert: array(Module._env_cert_ptr(), gridN),
      ratio: ratio
    };
    redraw();
  }

  function colorRatio(t) {
    /* Diverging false color for the error ratio:
       0   (<<1, certified worse) -> greenish cyan
       0.5 (=1, equal error)      -> deep blackish blue
       1   (>>1, legacy worse)    -> orange / red. */
    t = Math.max(0, Math.min(1, t));
    var stops = [[40, 220, 190], [12, 132, 120], [6, 12, 30], [150, 70, 25], [245, 130, 45]];
    var f = t * (stops.length - 1), k = Math.min(stops.length - 2, Math.floor(f));
    var g = f - k, a = stops[k], b = stops[k + 1];
    return [Math.round(a[0] + (b[0] - a[0]) * g),
            Math.round(a[1] + (b[1] - a[1]) * g),
            Math.round(a[2] + (b[2] - a[2]) * g)];
  }

  function color(t) {
    t = Math.max(0, Math.min(1, t));
    if (metricSel.value === 'ratio') return colorRatio(t);
    var stops = [[8, 20, 48], [24, 116, 180], [64, 204, 190], [245, 214, 80], [214, 45, 32]];
    var f = t * (stops.length - 1), k = Math.min(stops.length - 2, Math.floor(f));
    var g = f - k, a = stops[k], b = stops[k + 1];
    return [Math.round(a[0] + (b[0] - a[0]) * g),
            Math.round(a[1] + (b[1] - a[1]) * g),
            Math.round(a[2] + (b[2] - a[2]) * g)];
  }

  function transform(v) {
    if (logSel.checked) {
      var lo = Math.log10(Math.max(scale.lo, 1e-12));
      var hi = Math.log10(Math.max(scale.hi, 1e-11));
      return (Math.log10(Math.max(v, 1e-12)) - lo) / Math.max(1e-6, hi - lo);
    }
    return (v - scale.lo) / Math.max(1e-12, scale.hi - scale.lo);
  }

  function prepareField() {
    field = data[metricSel.value];
    var max = 0, min = Infinity;
    for (var i = 0; i < field.length; ++i) {
      var v = field[i];
      if (v > max) max = v;
      if (v > 0 && v < min) min = v;
    }
    if (metricSel.value === 'ratio') {
      scale.lo = 0.01; scale.hi = 100.0;   /* log midpoint = 1 (equal error) */
    } else {
      scale.lo = min;
      scale.hi = max;
    }
    var ramp = 'linear-gradient(90deg';
    for (var k = 0; k <= 8; ++k) {
      var c = color(k / 8);
      ramp += ',rgb(' + c[0] + ',' + c[1] + ',' + c[2] + ') ' + (k * 12.5) + '%';
    }
    legend.style.background = ramp + ')';
    if (metricSel.value === 'ratio') {
      tick0.textContent = '0.01 certified worse';
      tick1.textContent = '1 equal error';
      tick2.textContent = '100 legacy worse';
    } else {
      tick0.textContent = min.toExponential(1);
      tick1.textContent = ((min + max) / 2).toExponential(1);
      tick2.textContent = max.toExponential(1);
    }
  }

  function drawHeat() {
    var ctx = heat.getContext('2d');
    var off = document.createElement('canvas');
    off.width = gridN; off.height = gridN;
    var octx = off.getContext('2d');
    var img = octx.createImageData(gridN, gridN);
    for (var j = 0; j < gridN; ++j) {
      for (var i = 0; i < gridN; ++i) {
        var idx = (gridN - 1 - j) * gridN + i;
        var c = color(transform(field[idx]));
        var p = (j * gridN + i) * 4;
        img.data[p] = c[0]; img.data[p + 1] = c[1]; img.data[p + 2] = c[2]; img.data[p + 3] = 255;
      }
    }
    octx.putImageData(img, 0, 0);
    ctx.imageSmoothingEnabled = false;
    ctx.drawImage(off, 0, 0, heat.width, heat.height);
    var eta = parseFloat(etaSel.value);
    if (eta > 1) {
      var cc = Math.sqrt(1 - 1 / (eta * eta));
      var x = domainSel.value === 'zoom' ? 0
            : domainSel.value === 'log' ? 0.5 * heat.width
            : (cc - 1 / 64) / (1 - 1 / 64) * heat.width;
      ctx.strokeStyle = '#ffffff'; ctx.setLineDash([5, 4]); ctx.lineWidth = 1.5;
      ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, heat.height); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = '#ffffff'; ctx.font = '12px sans-serif';
      ctx.fillText('TIR  c < ' + cc.toFixed(3), Math.max(4, x - 90), 18);
    }
    ctx.fillStyle = 'rgba(255,255,255,0.85)'; ctx.font = '12px sans-serif';
    ctx.fillText('c →', heat.width - 42, heat.height - 10);
    ctx.save(); ctx.translate(12, heat.height - 80); ctx.rotate(-Math.PI / 2);
    ctx.fillText('α →', 0, 0); ctx.restore();
  }

  function drawSurf() {
    var ctx = surf.getContext('2d');
    ctx.fillStyle = '#000'; ctx.fillRect(0, 0, surf.width, surf.height);
    var cx = surf.width / 2, cy = surf.height * 0.62;
    var step = gridN > 64 ? 2 : 1;
    var pts = [];
    for (var j = 0; j < gridN; j += step) {
      for (var i = 0; i < gridN; i += step) {
        var x = 2 * (i / (gridN - 1)) - 1;
        var y = 2 * (j / (gridN - 1)) - 1;
        var z = transform(field[j * gridN + i]) * 1.3 - 0.65;
        var rx = x * Math.cos(yaw) - y * Math.sin(yaw);
        var ry = x * Math.sin(yaw) + y * Math.cos(yaw);
        var sy = z * Math.cos(pitch) - ry * Math.sin(pitch);
        var depth = z * Math.sin(pitch) + ry * Math.cos(pitch);
        pts.push({ x: cx + rx * 170 * zoom, y: cy + sy * 140 * zoom, d: depth,
                   c: color(transform(field[j * gridN + i])) });
      }
    }
    pts.sort(function (a, b) { return a.d - b.d; });
    for (var k = 0; k < pts.length; ++k) {
      ctx.fillStyle = 'rgb(' + pts[k].c[0] + ',' + pts[k].c[1] + ',' + pts[k].c[2] + ')';
      var s = 2.2 * zoom;
      ctx.fillRect(pts[k].x - s, pts[k].y - s, s * 2, s * 2);
    }
    ctx.fillStyle = '#8b949e'; ctx.font = '12px sans-serif';
    ctx.fillText('drag: rotate   wheel: zoom', 10, surf.height - 12);
  }

  function drawProbe() {
    var ctx = probeCv.getContext('2d');
    var W = probeCv.width, H = probeCv.height;
    ctx.fillStyle = '#000'; ctx.fillRect(0, 0, W, H);
    var etaProbe = parseFloat(etaSel.value);
    var exiting = etaProbe > 1;
    document.getElementById('probeTitle').textContent =
      'Live worst-case probe — direct binary32 Fresnel ' +
      (exiting ? 'at the critical angle' : 'at grazing incidence');
    var n = Module._critical_probe(etaProbe, 64);
    if (!n) return;
    document.getElementById('probeNote').textContent = exiting
      ? 'Orange: legacy direct evaluation. Green: certified surrogate. Dashed: 1.5e-3 '
        + 'energy reserve. x = log10(c - c_crit); y = log10|F32 - Fexact|. The certified '
        + 'curve is flat until the one-ulp sliver where c cannot resolve Delta — that '
        + 'sliver has O(u) measure, so its albedo contribution is negligible.'
      : 'Entering IOR has no total internal reflection; the probe sweeps grazing c '
        + '(log10 c from -4 to 0). The legacy relative error still grows like 1/c, '
        + 'while the certified curve stays bounded; both are below the 1.5e-3 reserve here.';
    var d = array(Module._probe_d_ptr(), 8).subarray(0, n);
    var leg = array(Module._probe_legacy_ptr(), 8).subarray(0, n);
    var cert = array(Module._probe_cert_ptr(), 8).subarray(0, n);
    // x: log10(delta) from -8 to 0 (entering probes grazing c: same axis, labelled via eta)
    var xmin = -8, xmax = 0, ymin = -8, ymax = -2;
    function px(i) { return 46 + (Math.log10(Math.max(d[i], 1e-12)) - xmin) / (xmax - xmin) * (W - 60); }
    // Larger errors plot higher: ymax at the top (y = 18), ymin at the bottom (y = H - 22).
    function py(v) { return (H - 22) - (Math.min(ymax, Math.max(ymin, Math.log10(Math.max(v, 1e-12)))) - ymin) / (ymax - ymin) * (H - 40); }
    ctx.strokeStyle = '#30363d'; ctx.lineWidth = 1;
    for (var g = ymin; g <= ymax; ++g) {
      var yy = py(Math.pow(10, g));
      ctx.beginPath(); ctx.moveTo(46, yy); ctx.lineTo(W - 14, yy); ctx.stroke();
      ctx.fillStyle = '#8b949e'; ctx.font = '11px sans-serif';
      ctx.fillText('1e' + g, 6, yy + 4);
    }
    ctx.setLineDash([5, 4]); ctx.strokeStyle = '#d29922';
    var yb = py(1.5e-3);
    ctx.beginPath(); ctx.moveTo(46, yb); ctx.lineTo(W - 14, yb); ctx.stroke();
    ctx.setLineDash([]);
    function plot(vals, color) {
      ctx.strokeStyle = color; ctx.lineWidth = 2; ctx.beginPath();
      for (var i = 0; i < n; ++i) {
        var X = px(i), Y = py(vals[i]);
        if (i === 0) ctx.moveTo(X, Y); else ctx.lineTo(X, Y);
      }
      ctx.stroke();
    }
    plot(leg, '#f0883e');
    plot(cert, '#3fb950');
    ctx.fillStyle = '#8b949e'; ctx.font = '11px sans-serif';
    ctx.fillText('Δ=1e-8', 46, H - 6);
    ctx.fillText('Δ=1', W - 70, H - 6);
    var worstL = 0, worstC = 0;
    for (var i = 0; i < n; ++i) { worstL = Math.max(worstL, leg[i]); worstC = Math.max(worstC, cert[i]); }
    ctx.fillStyle = '#e6edf3';
    ctx.fillText('probe worst: legacy ' + worstL.toExponential(2) + '   certified ' + worstC.toExponential(2), W - 360, 20);
  }

  function stats() {
    var max = 0, sum = 0, over = 0;
    var sample = [];
    for (var i = 0; i < field.length; ++i) {
      var v = field[i];
      if (v > max) max = v;
      sum += v;
      if (v > 1.5e-3) over++;
      if ((i & 31) === 0) sample.push(v);
    }
    sample.sort(function (a, b) { return a - b; });
    var p95 = sample[Math.floor(sample.length * 0.95)] || 0;
    var s = 'metric      ' + metricSel.value + '\n' +
            'max         ' + max.toExponential(3) + '\n' +
            'mean        ' + (sum / field.length).toExponential(3) + '\n' +
            'p95         ' + p95.toExponential(3) + '\n' +
            'cells > 1.5e-3  ' + (100 * over / field.length).toFixed(2) + '%';
    statsEl.textContent = s;
  }

  function updateDocs() {
    var d = METRIC_DOC[metricSel.value];
    metricDoc.innerHTML = '<dt>' + d.name + '</dt><dd>' + d.body + '</dd>';
  }

  function updateAnalysis() {
    var L = data.err_legacy, C = data.err_cert;
    var maxL = 0, maxC = 0, sumL = 0, sumC = 0, legacyWorse = 0, certWorse = 0;
    for (var i = 0; i < L.length; ++i) {
      maxL = Math.max(maxL, L[i]); maxC = Math.max(maxC, C[i]);
      sumL += L[i]; sumC += C[i];
      if (L[i] > C[i]) legacyWorse++; else certWorse++;
    }
    var n = L.length;
    var worstEnv = 0;
    for (var i = 0; i < data.env_legacy.length; ++i)
      worstEnv = Math.max(worstEnv, data.env_legacy[i]);
    analysisEl.textContent =
      'over ' + n + ' sampled cells (W_R reference used for this grid)\n' +
      'max |err|        legacy  ' + maxL.toExponential(3) + '   certified  ' + maxC.toExponential(3) + '\n' +
      'mean |err|       legacy  ' + (sumL / n).toExponential(3) + '   certified  ' + (sumC / n).toExponential(3) + '\n' +
      'legacy worse at  ' + (100 * legacyWorse / n).toFixed(1) + '% of cells;  certified worse at ' +
        (100 * certWorse / n).toFixed(1) + '%\n' +
      'legacy envelope  max ' + worstEnv.toExponential(2) + ' (capped at 1e4)   certified envelope '
        + data.env_cert[0].toExponential(2) + ' (uniform)\n' +
      'Reading: pointwise wins are local. The proof needs the ENVELOPE column: legacy has no finite\n' +
      'uniform bound; the certified bound fits the 1.5e-3 reserve. See the metric legend above.';
  }

  function redraw() {
    if (!data) return;
    prepareField();
    updateDocs();
    updateAnalysis();
    drawHeat();
    drawSurf();
    drawProbe();
    stats();
  }

  function bind(el, ev, fn) { el.addEventListener(ev, fn); }
  bind(etaSel, 'change', compute);
  bind(muSel, 'input', function () { muVal.textContent = muSel.value; compute(); });
  bind(metricSel, 'change', redraw);
  bind(nSel, 'change', compute);
  bind(domainSel, 'change', compute);
  bind(logSel, 'change', redraw);

  var dragging = false, lastX = 0, lastY = 0;
  bind(surf, 'pointerdown', function (e) {
    dragging = true; lastX = e.clientX; lastY = e.clientY; surf.setPointerCapture(e.pointerId);
  });
  bind(surf, 'pointermove', function (e) {
    if (!dragging) return;
    yaw += (e.clientX - lastX) * 0.01;
    pitch = Math.max(-1.4, Math.min(1.4, pitch + (e.clientY - lastY) * 0.01));
    lastX = e.clientX; lastY = e.clientY; drawSurf();
  });
  bind(surf, 'pointerup', function () { dragging = false; });
  bind(surf, 'wheel', function (e) {
    e.preventDefault();
    zoom = Math.max(0.5, Math.min(2.5, zoom * (e.deltaY < 0 ? 1.1 : 0.9)));
    drawSurf();
  }, { passive: false });

  window.demoReady = function () { compute(); };
})();
