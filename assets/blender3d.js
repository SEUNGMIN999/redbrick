/* =====================================================================
   블렌더 모형 입히기 · 가볍게 그리기
   - 블렌더에서 만든 모형과 미리 계산한 빛(빛 지도 · 꼭짓점 빛)을 게임에 입혀요.
   - 원래 물체는 지우지 않고 화면에서만 숨겨요: 충돌 · 누르기 · 가림 판정과 이야기는 그대로예요.
   - 파일은 NET 이 급한 차례대로 받아 오고, 받지 못한 것은 원래 모습으로 진행해요.
   묶음 파일(.rbm): gzip 으로 묶은 RBM2 = 머리말(JSON) + 바이트 층(앞 점으로 어림한 값과의 차이)
   ===================================================================== */
const B3D = (() => {
  const HID = 1 << 30;                                    // 화면엔 안 보이고 누르기 판정에는 맞는 층(성능 코드와 같은 약속)
  const B = { sets: {}, ready: false, failed: false, cover: new Map(), mirrors: [], shellEras: [], job: {} };
  const texs = {}, blank = canvasTex(4, 4, (g, w, h) => { g.fillStyle = '#fff'; g.fillRect(0, 0, w, h); }).image, most = Math.min(8, renderer.capabilities.getMaxAnisotropy());
  // 그림은 틀을 먼저 만들고, 차례가 되면 채워요. 끝내 받지 못하면 흰 칸으로 두어 모형의 색만 보여요
  const fill = (t, n) => { t.ready = NET.get(n + '.webp', 4).then(im => im, () => blank).then(im => { t.image = im; t.needsUpdate = true; return t; }); return t; };
  const tex = (n, rep = true) => texs[n] || (texs[n] = (() => { const t = new THREE.Texture(); if (rep) t.wrapS = t.wrapT = THREE.RepeatWrapping; t.anisotropy = most; return fill(t, n); })());
  // 구운 빛 그림: 작은 그림으로 줄여 두지 않아요
  const light = n => { const t = new THREE.Texture(); t.wrapS = t.wrapT = THREE.ClampToEdgeWrapping; t.generateMipmaps = false; t.minFilter = THREE.LinearFilter; return fill(t, n); };

  const rest = () => new Promise(r => { const c = rest.c || (rest.c = new MessageChannel()); c.port1.onmessage = () => { const f = rest.q; rest.q = []; f.forEach(k => k()); }; (rest.q = rest.q || []).push(r); c.port2.postMessage(0); });
  async function unpack(url) {
    if (NET.LITE) throw new Error('가벼운 모습');
    const ab = await NET.get(url, 4), u = new Uint8Array(ab, 0, 2);
    return u[0] === 0x1f && u[1] === 0x8b ? new Response(new Blob([ab]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer() : ab;
  }
  // 덩어리 하나 풀기: 앞 점들로 어림한 값에 차이를 더해 되살려요
  function mesh(m, d, at) {
    const n = m.v, ni = m.i, X = n > 65535 ? new Uint32Array(ni) : new Uint16Array(ni), A = new Int32Array(n), Q = new Int32Array(n), C = new Int32Array(n), E = new Int32Array(n), T = new Int32Array(n); let a = at.i0, b = at.i1, hw = 0; at.i0 += ni; at.i1 += ni;
    for (let i = 0; i < ni; i += 3) for (let j = 0; j < 3; j++) {
      const c = d[a++] | d[b++] << 8, v = hw - c; X[i + j] = v; if (c) continue; hw++;
      if (j === 2) { const p = X[i], q = X[i + 1]; let r = -1; for (let s = i - 3, k = 0; s >= 0 && k < 4 && r < 0; s -= 3, k++) { const x = X[s], y = X[s + 1], z = X[s + 2]; if (p === x) r = q === y ? z : q === z ? y : -1; else if (p === y) r = q === x ? z : q === z ? x : -1; else if (p === z) r = q === x ? y : q === y ? x : -1; }
        Q[v] = q; E[v] = p; if (r < 0) { A[v] = q; C[v] = q; } else { A[v] = p; C[v] = r; } }
      else A[v] = Q[v] = C[v] = E[v] = j ? X[i] : v - 1;
    }
    const wide = (k, h, out, w, j, lo, st) => { let z = d[at[k]] | d[at[h]] << 8, o = at[k], p = at[h]; at[k] += n; at[h] += n; T[0] = (z >>> 1 ^ -(z & 1)) & 0xffff; out[j] = T[0] * st + lo; for (let v = 1; v < n; v++) { z = d[o + v] | d[p + v] << 8; const q = T[A[v]] + T[Q[v]] - T[C[v]] + (z >>> 1 ^ -(z & 1)) & 0xffff; T[v] = q; out[v * w + j] = q * st + lo; } };
    const byte = (k, out) => { const o = at[k]; at[k] += n; let z = d[o]; out[0] = z >>> 1 ^ -(z & 1); for (let v = 1; v < n; v++) { z = d[o + v]; out[v] = (out[E[v]] + out[Q[v]] >> 1) + (z >>> 1 ^ -(z & 1)); } };
    // 세 바이트 자료는 네 바이트 간격으로 두어요(태블릿 그래픽이 다시 옮겨 담지 않게)
    const four = o => new THREE.InterleavedBufferAttribute(new THREE.InterleavedBuffer(o, 4), 3, 0, true);
    const color = k => { const Y = new Uint8Array(n), U = new Uint8Array(n), o = new Uint8Array(n * 4); byte(k + 'Y', Y); byte(k + 'U', U); for (let v = 0; v < n; v++) { o[v * 4] = U[v] + Y[v] - 128; o[v * 4 + 1] = Y[v]; } byte(k + 'V', U); for (let v = 0; v < n; v++) { o[v * 4 + 2] = U[v] + Y[v] - 128; o[v * 4 + 3] = 255; } return four(o); };
    const g = new THREE.BufferGeometry(), P = new Float32Array(n * 3); for (let j = 0; j < 3; j++) wide('p' + j, 'p' + (j + 3), P, 3, j, m.pl[j], m.ps[j]); g.setAttribute('position', new THREE.BufferAttribute(P, 3));
    if (m.a.includes('c')) g.setAttribute('color', color('c')); if (m.a.includes('d')) g.userData.c2 = color('d'); if (m.a.includes('e')) g.userData.c3 = color('e');
    if (m.a.includes('u')) { const u = new Float32Array(n * 2); for (let j = 0; j < 2; j++) wide('u' + j, 'u' + (j + 2), u, 2, j, m.ul[j], m.us[j]); g.setAttribute('uv', new THREE.BufferAttribute(u, 2)); }
    if (m.a.includes('w')) { const u = new Float32Array(n * 2); for (let j = 0; j < 2; j++) wide('w' + j, 'w' + (j + 2), u, 2, j, 0, 1 / 16383); g.setAttribute('uv2', new THREE.BufferAttribute(u, 2)); }
    if (m.a.includes('n')) { const o = new Int8Array(n * 4), t = new Int8Array(n); for (let j = 0; j < 3; j++) { byte('n' + j, t); for (let v = 0; v < n; v++) o[v * 4 + j] = Math.max(-127, Math.min(127, t[v] * 4)); } g.setAttribute('normal', four(o)); }
    g.setIndex(new THREE.BufferAttribute(X, 1)); g.computeBoundingSphere(); return { room: m.r, cls: m.m, tag: m.t || '', geo: g };
  }
  // 한꺼번에 풀면 화면이 멈칫하므로, 조금씩 풀고 쉬어요
  async function parse(ab) {
    const H = JSON.parse(new TextDecoder().decode(new Uint8Array(ab, 8, new DataView(ab).getUint32(4, true)))), d = new Uint8Array(ab, 8 + new DataView(ab).getUint32(4, true)), at = Object.assign({}, H.s), meshes = []; let t = performance.now();
    for (const m of H.meshes) { meshes.push(mesh(m, d, at)); if (performance.now() - t > 6) { await rest(); t = performance.now(); } }
    return { cmax: H.cmax, extra: H.extra || {}, meshes };
  }
  // 놋쇠 느낌을 내는 작은 구슬 그림
  const brassCap = canvasTex(128, 128, (g, w, h) => { g.fillStyle = '#2b1c08'; g.fillRect(0, 0, w, h); const r = (x, y, s, c, a) => { const gr = g.createRadialGradient(x, y, 0, x, y, s); gr.addColorStop(0, c); gr.addColorStop(1, a); g.fillStyle = gr; g.fillRect(0, 0, w, h); };
    r(64, 64, 64, '#a87b34', 'rgba(74,48,16,0)'); r(46, 40, 44, 'rgba(255,226,150,.95)', 'rgba(255,214,120,0)'); r(92, 88, 30, 'rgba(214,150,70,.6)', 'rgba(214,150,70,0)'); g.fillStyle = 'rgba(255,248,220,.95)'; g.beginPath(); g.ellipse(44, 34, 9, 5, -.6, 0, 7); g.fill(); });
  const basic = o => new THREE.MeshBasicMaterial(Object.assign({ fog: false, toneMapped: false }, o));
  B.mats = {};
  function material(set, m, lm) {
    const key = set + ':' + m.cls; if (B.mats[key]) return B.mats[key];
    const S = B.look[set], c = S.cmax, L = { lightMap: lm, lightMapIntensity: 2 }, V = { vertexColors: true }; let r;
    switch (m.cls) {
      case 'L_floor': r = basic({ map: tex(S.floor), ...L }); break;
      case 'L_wall': r = basic({ map: tex(S.wall), ...L }); break;
      case 'L_ceil': r = basic({ map: tex(S.ceil || S.wall), ...L }); break;
      case 'L_rug': r = basic({ map: tex('b3_rug', false), ...L }); break;
      case 'L_runner': r = basic({ map: tex('b3_runner', false), ...L }); break;
      case 'wood': r = basic({ map: tex('b3_wood'), ...V }); break;
      case 'cloth': r = basic({ map: tex('b3_cloth'), ...V }); break;
      case 'stone': r = basic({ map: tex('b3_stone'), ...V }); break;
      case 'map': r = basic({ map: tex('b3_globe'), ...V }); break;
      case 'curtain': r = basic({ ...V, side: THREE.DoubleSide }); r.userData.tint = new THREE.Color(S.curtain); break;
      case 'pane': r = basic({ map: tex(S.pane, false), transparent: true, opacity: S.haze, depthWrite: false }); break;
      case 'brass': r = new THREE.MeshMatcapMaterial({ matcap: brassCap, vertexColors: true, fog: false, toneMapped: false }); break;
      case 'mirror': r = basic({ color: 0xffffff }); r.userData.tint = new THREE.Color(0x9fb0b6); break;
      default: r = basic(V);
    }
    r.userData.k = m.cls[0] === 'L' || m.cls === 'pane' || m.cls === 'mirror' ? 1 : c; r.userData.cls = m.cls; r.userData.set = set; B.mats[key] = r; return r;
  }
  B.look = { old: { cmax: 1.7, floor: 'b3_floor_old', wall: 'b3_wall_old', pane: 'b3_pane_old', haze: .34, curtain: 0x8b322d }, now: { cmax: 1.7, floor: 'b3_floor_now', wall: 'b3_wall_now', pane: 'b3_pane_now', haze: .8, curtain: 0xffffff } };
  // 묶음에 쓰인 그림이 모두 들어올 때까지 기다려요(바닥이 까맣게 보이는 일 없게)
  B.maps = objs => { const s = new Set(); objs.forEach(o => (Array.isArray(o.material) ? o.material : [o.material]).forEach(m => ['map', 'lightMap', 'bumpMap'].forEach(k => m && m[k] && m[k].ready && s.add(m[k])))); return Promise.all([...s].map(x => x.ready)); };
  const HAZE = {}, haze = n => HAZE[n] || (HAZE[n] = (() => { const [cl, wl, lo, fl] = n === 'old' ? ['#d6cab2', '#c3b598', '#3b281c', '#5b3e29'] : ['#efe6d8', '#e2d6c4', '#d8cab6', '#b98d5b'];   // 거울에 비칠 방을 찍기 전: 천장 · 벽 · 벽널 · 바닥 빛깔
    const face = st => { const c = document.createElement('canvas'); c.width = c.height = 32; const g = c.getContext('2d'), gr = g.createLinearGradient(0, 0, 0, 32); st.forEach(([a, k]) => gr.addColorStop(a, k)); g.fillStyle = gr; g.fillRect(0, 0, 32, 32); return c; }, s = face([[0, cl], [.24, cl], [.34, wl], [.52, wl], [.57, lo], [.62, lo], [.68, fl], [1, fl]]);
    const x = new THREE.CubeTexture([s, s, face([[0, cl]]), face([[0, fl]]), s, s]); x.needsUpdate = true; return x; })());
  async function addSet(name, url, lit) {
    const lm = lit ? light(lit) : null, P = await parse(await unpack(url)), g = new THREE.Group(), S = { g, all: [], extra: P.extra }; g.name = 'b3d-' + name; if (B.look[name]) B.look[name].cmax = P.cmax;
    P.meshes.forEach(m => {
      let mt; const o = new THREE.Mesh(m.geo);
      if (m.cls === 'tex') {                                  // 글씨·그림 판: 원래 판의 그림을 그대로 쓰고 구운 빛만 곱해요
        const src = B.src && B.src(m.tag); if (!src) return; const sm = src.material;
        mt = basic({ map: sm.map, vertexColors: true, transparent: sm.transparent, alphaTest: sm.alphaTest, side: sm.side, polygonOffset: true, polygonOffsetFactor: 0, polygonOffsetUnits: -3 }); mt.userData = { k: P.cmax, cls: 'tex', set: name, col: sm.color }; B.mats[name + ':tex:' + m.tag] = mt;
        o.onBeforeRender = () => { const t = src.material.map; if (t && t.paint) t.paint(); if (mt.map !== t) { mt.map = t; mt.needsUpdate = true; } };
      } else if (m.cls === 'mirror') { mt = material(name, m, lm).clone(); mt.userData = { k: 1, cls: 'mirror', set: name, tint: new THREE.Color(0xd7dfdc) }; mt.envMap = haze(name); mt.combine = THREE.MultiplyOperation; mt.reflectivity = 1; B.mats[name + ':mirror:' + m.room] = mt; B.mirrors.push({ o, mt, set: name, room: m.room, seen: {} }); }
      else mt = material(name, m, lm);
      o.material = mt; o.userData.batch = true; o.userData.room = m.room; o.userData.tag = m.tag; o.userData.cls = m.cls; o.raycast = () => {}; o.matrixAutoUpdate = false; S.all.push(o);
      if (m.tag === 'bdoor') { const pv = doors.back.pivot; pv.updateMatrixWorld(true); o.matrix.copy(pv.matrixWorld).invert(); if (Math.abs(pv.rotation.y) > 1e-3) o.matrix.makeTranslation(-pv.position.x, -pv.position.y, -pv.position.z); pv.add(o); } else g.add(o);
    });
    g.visible = false; g.matrixAutoUpdate = false; await B.maps(S.all); scene.add(g); if (typeof WARM !== 'undefined') WARM.add(S.all); B.sets[name] = S; return S;
  }
  // 숨길 원래 물체: 시대마다 어느 묶음이 대신하는지 적어 두고, 그 묶음이 들어온 다음에만 숨겨요
  const SET_OF = { y1919: 'old', y1944: 'old', present: 'now' }, back = o => { if (o.layers.mask & HID && !o._hm) LAYV.v++, o.layers.mask = (o.layers.mask & ~HID) | 1; };
  B.hide = (o, eras, set) => { if (!o || !o.traverse) return; o.traverse(c => { if (!(c.isMesh || c.isInstancedMesh || c.isSprite || c.isLine)) return; let p = B.cover.get(c); if (!p) B.cover.set(c, p = {}); eras.forEach(e => { p[e] = set || SET_OF[e]; }); c.userData.batch = true; }); };
  // 끝내 받지 못한 묶음이 맡은 물체는 원래대로 되돌려요
  B.dropSet = set => { (B.failedSets = B.failedSets || []).push(set); B.shellEras = B.shellEras.filter(e => SET_OF[e] !== set); B.cover.forEach((p, o) => { let any = false; for (const e in p) { if (p[e] === set) delete p[e]; else any = true; } if (!any) { B.cover.delete(o); delete o.userData.batch; back(o); } }); };
  B.applyCover = () => { B.cover.forEach((p, o) => { const s = p[curEra]; if (s && B.sets[s]) { if (o.layers.mask & 1) LAYV.v++, o.layers.mask = (o.layers.mask & ~1) | HID; } else back(o); }); };
  // 물체 이름표: 모양·크기·자리로 만든 글자(전시물에 구운 빛을 짝지을 때 써요)
  const _kp = new THREE.Vector3();
  B.keyOf = o => { const g = o.geometry, p = g.parameters || {}, r = x => Math.round(x * 100) / 100; o.getWorldPosition(_kp); return g.type.replace('Geometry', '').slice(0, 3) + ['width', 'height', 'depth', 'radius', 'radiusTop'].map(k => p[k] == null ? '' : r(p[k])).join('_') + '@' + r(_kp.x) + ',' + r(_kp.y) + ',' + r(_kp.z) + (g.type === 'PlaneGeometry' ? '|' + r(o.matrixWorld.elements[8]) + r(o.matrixWorld.elements[10]) : ''); };
  B.addSet = addSet; B.tex = tex; B.light = light; B.basic = basic; B.parse = parse; B.unpack = unpack; B.brassCap = brassCap; B.uncover = o => { B.cover.delete(o); delete o.userData.batch; back(o); };
  return B;
})();

/* ---------- 1. 어떤 물체를 대신하는지 ---------- */
const INVIS = new THREE.MeshBasicMaterial({ visible: false });
{
  scene.updateMatrixWorld(true);
  const OLD = ['y1919', 'y1944'], NOW = ['present'], ALL = OLD.concat(NOW), P = new THREE.Vector3(), near = (a, b, e = 0.03) => Math.abs(a - b) < e;
  const nowOn = typeof B3D_NOW !== 'undefined';
  const eraOf = new Map(); ERA_REG.forEach(r => r.objs.forEach(o => o.traverse(c => eraOf.set(c, r.eras))));
  const inB = p => Math.abs(p.x) < 10 && p.z > -6 && p.z < 7.5 && p.y > -0.3 && p.y < 8.05;
  B3D.shellEras = nowOn ? ALL.slice() : OLD.slice();              // 뼈대(바닥·벽·천장·창)를 새 모형으로 바꾼 시대
  const isText = o => { const m = o.material, q = o.geometry.parameters; return o.geometry.type === 'PlaneGeometry' && m && m.map && m.map.isCanvasTexture && q.width < 3 && q.height < 3; };
  // 뼈대: 바닥 · 층 사이 판 · 천장 · 천장 장식 · 안쪽 창 · 커튼 · 문틀 · 계단 · 아치 벽
  const shell = [];
  scene.children.forEach(o => {
    if (!o.isMesh) return; const p = o.position, g = o.geometry, q = g.parameters || {}, m = o.material;
    const flat = near(Math.abs(o.rotation.x), Math.PI / 2);
    if (g.type === 'PlaneGeometry' && flat && near(p.y, 0.03) && ((q.width === 20 && q.height === 12) || (q.width === 6 && q.height === 1.5))) shell.push(o);
    else if (g.type === 'BoxGeometry' && near(p.y, 3.9) && q.height === 0.2 && inB(p)) shell.push(o);
    else if (g.type === 'PlaneGeometry' && flat && (near(p.y, 7.98) && q.width === 20 || q.width === 1.6 && q.height === 1.6 && (near(p.y, 3.79) || near(p.y, 7.96)))) shell.push(o);
    else if (m === WIN.in || (m === WIN.hole && p.z < 6.05 && p.z > -6.05) || m === M.curtain) shell.push(o);
    else if (g.type === 'BoxGeometry' && m === M.darkwood && (near(Math.abs(p.x), 3.17, .005) || near(Math.abs(p.x), 2.83, .005)) && q.width === 0.06) shell.push(o);
    else if (g.type === 'ExtrudeGeometry' && m === M.plaster && near(p.z, 5.88)) shell.push(o);
    else if (g.type === 'BoxGeometry' && m === M.trim && near(p.y, 4.22) && near(p.z, -5.8)) shell.push(o);
  });
  ['stairsUp', 'stairsDown'].forEach(id => interactables[id] && interactables[id].obj.traverse(c => { if (c.isMesh && !isText(c) && !(c.material && c.material.visible === false)) shell.push(c); }));
  B3D.shell = shell; shell.forEach(o => B3D.hide(o, B3D.shellEras));
  doors.back.pivot.children.slice().forEach(o => B3D.hide(o, B3D.shellEras));                       // 뒷문
  // 벽: 안쪽 면만 비우고 바깥 벽돌은 그대로
  B3D.walls = WALLS.filter(w => w.isMesh && w.parent === scene && Array.isArray(w.material) && w.material.some(m => m === M.wallIn || m === M.plaster)).map(w => ({ w, a: w.material, b: w.material.map(m => m === M.wallIn || m === M.plaster ? INVIS : m), c: w.material.map(m => m === M.wallIn || m === M.plaster ? m : INVIS), d: w.material.map(() => INVIS) }));
  B3D.setWalls = on => B3D.walls.forEach(x => { x.w.material = B3D.extOn ? (on ? x.d : x.c) : (on ? x.b : x.a); });
  // 옛 가구(1919 · 1944): 액자 속 그림 · 글씨 판 · 망원경 · 전신기는 그대로 두고 나머지만
  const keep = new Set(); const K = o => o && o.traverse && o.traverse(c => keep.add(c));
  markMeshes.forEach(K); pieceMeshes.forEach(K); ['tele', 'window'].forEach(id => interactables[id] && K(interactables[id].obj)); if (window.MIRROR && MIRROR.mg) K(MIRROR.mg); scene.children.forEach(o => { if (o.isGroup && near(o.position.x, -7.8) && near(o.position.z, 4.95)) K(o); });
  scene.children.forEach(top => { if (top.isLight || top === mxRoot) return; top.traverse(o => {
    if (!(o.isMesh) || keep.has(o) || (B3D.cover.has(o) && B3D.cover.get(o).y1919) || o.userData.iid && /^(npc|art|piece|mark)/.test(o.userData.iid)) return; const e = eraOf.get(o); if (!e || !e.includes('y1919') || !(e.includes('y1944') || e.includes('present'))) return;
    o.getWorldPosition(P); if (!inB(P) || isText(o)) return; const m = o.material; if (o.geometry.type === 'PlaneGeometry' && m.map && !m.map.isCanvasTexture) return;   // 액자 그림
    if (o.geometry.type === 'PlaneGeometry' && m.map && m.map.isCanvasTexture && o.parent !== scene && o.geometry.parameters.width === 1.2) return;
    B3D.hide(o, OLD);
  }); });
  // 지금 전시실: 이름표(모양·크기·자리)로 원래 전시물을 찾아 구운 모형과 짝지어요
  if (nowOn) {
    const km = new Map(); scene.traverse(o => { if (o.isMesh) { const k = B3D.keyOf(o); km.has(k) ? km.get(k).push(o) : km.set(k, [o]); } });
    B3D.partWalls = [];                                             // 전시 가벽은 시야 가림 판정에 쓰이므로 층은 두고 재질만 비워요
    B3D_NOW.cover.forEach(k => (km.get(k) || []).forEach(o => WALLS.includes(o) ? B3D.partWalls.push(o) : B3D.hide(o, NOW)));
    B3D.src = tag => { const a = km.get(B3D_NOW.keys[+tag.slice(1)]); return a && a[0]; };
    const mv = B3D_NOW.move || {}, dv = new THREE.Vector3(); for (const k in mv) (km.get(k) || []).forEach(o => { const d = mv[k]; o.getWorldPosition(dv); dv.x += d[0]; dv.y += d[1]; dv.z += d[2]; o.parent.worldToLocal(dv); o.position.copy(dv); if (d.length > 3) o.scale.set(d[3], d[4], d[5]); });
    (B3D_NOW.drop || []).forEach(k => (km.get(k) || []).forEach(o => { o.visible = false; }));
    // 가벽을 옮긴 만큼 충돌 자리도
    colliders.forEach(c => { if (near(c.z1, -1.07, .01) && near(c.z2, -.93, .01) && c.x2 < -2.9) { c.z1 -= .25; c.z2 -= .25; } else if (near(c.x1, -6.65, .01) && near(c.x2, -6.51, .01) && near(c.z2, -1, .01)) c.z2 = -1.2; }); scene.updateMatrixWorld(true);
  }
}

/* ---------- 2. 시대 · 방 · 밝기에 맞춰 켜고 끄기 ---------- */
B3D.update = (() => {
  let lastEra = null, lastKey = '', lastK = '', dirtyMir = null;
  const cur = { y1919: 'old', y1944: 'old', present: 'now' }, FLOOR = { y1919: 'b3_floor_old', y1944: 'b3_floor_war' }, WALL = { y1919: 'b3_wall_old', y1944: 'b3_wall_war' }, CURT = { y1919: 0x8b322d, y1944: 0x26262b };
  const active = () => B3D.shellEras.includes(curEra) && B3D.sets[cur[curEra]];
  function eraChange() {
    clearTimeout(leanT); leanT = setTimeout(lean, 12000);
    B3D.applyCover(); const on = active();
    B3D.setWalls(on); if (B3D.sets.now) (B3D.partWalls || []).forEach(o => { o.material = INVIS; });
    if (B3D.sets.old) { B3D.lightPapers(); const pOn = on && cur[curEra] === 'old'; B3D.papers.forEach(p => { p.o.material = pOn ? p.b : p.a; }); }
    if (cur[curEra] === 'old' && B3D.sets.old) { const m = B3D.mats, sw = (n, ...ks) => { const t = B3D.tex(n); if (t.image) ks.forEach(k => { m[k].map = t; }); else t.ready.then(() => B3D.refresh()); }; sw(FLOOR[curEra], 'old:L_floor'); sw(WALL[curEra], 'old:L_wall', 'old:L_ceil'); if (m['old:curtain']) m['old:curtain'].userData.tint.setHex(CURT[curEra]); }
    lastK = '';
  }
  B3D.refresh = () => { lastEra = null; };
  const lean = () => { const other = cur[curEra] === 'old' ? 'now' : 'old', S = B3D.sets[other]; if (!S || state.mode !== 'play') return; ['L_floor', 'L_wall'].forEach(k => { const m = B3D.mats[other + ':' + k]; if (m) [m.map, m.lightMap].forEach(t => t && t.dispose()); }); };
  let leanT = 0;
  // 1919 · 1944년 방의 액자 · 달력 · 벽보: 걸려 있는 벽의 구운 빛을 읽어 와 종이도 벽과 같은 밝기로 보이게 해요
  B3D.papers = []; B3D.lightPapers = () => {
    const S = B3D.sets.old; if (!S || B3D.papers.length) return; const P = new THREE.Vector3(), N = new THREE.Vector3(), ray = new THREE.Raycaster(), skip = new Set(); const cv = document.createElement('canvas'); cv.width = cv.height = 1; const cx = cv.getContext('2d', { willReadFrequently: true });
    [...markMeshes, ...pieceMeshes].forEach(o => o.traverse(c => skip.add(c))); if (interactables.window) interactables.window.obj.traverse(c => skip.add(c));
    const walls = S.all.filter(o => o.userData.cls === 'L_wall'), tmp = new THREE.Mesh(walls[0].geometry, new THREE.MeshBasicMaterial({ side: THREE.DoubleSide })), eraOf = new Map(); ERA_REG.forEach(r => r.objs.forEach(o => o.traverse(c => eraOf.set(c, r.eras))));
    const list = []; scene.updateMatrixWorld(true); scene.traverse(o => { const m = o.material, q = o.isMesh && o.geometry.type === 'PlaneGeometry' && o.geometry.parameters; if (!q || skip.has(o) || !m.map || !m.isMeshLambertMaterial || q.width < .3 || q.width > 1.6 || q.height > 1.15) return; const e = eraOf.get(o); if (e && !e.includes('y1919') && !e.includes('y1944')) return;
      o.getWorldPosition(P); if (Math.abs(P.x) > 9.95 || P.z < -5.95 || P.z > 7.47 || P.y < .2 || P.y > 7.9) return; for (let t = o; t; t = t.parent) if (t === mxRoot) return; list.push(o); });
    list.forEach((o, i) => { o.getWorldPosition(P); o.getWorldDirection(N); let hit = null; ray.set(P.clone().addScaledVector(N, .06), N.clone().negate()); ray.far = .5;
      for (const w of walls) { tmp.geometry = w.geometry; const h = []; THREE.Mesh.prototype.raycast.call(tmp, ray, h); h.sort((a, c) => a.distance - c.distance); if (h[0] && (!hit || h[0].distance < hit.h.distance)) hit = { h: h[0], w }; }
      let c = [.86, .8, .7]; if (hit && hit.h.uv2) { const im = hit.w.material.lightMap.image, u = hit.h.uv2, r = Math.round(im.width / 256); try { cx.drawImage(im, Math.max(0, u.x * im.width - r), Math.max(0, (1 - u.y) * im.height - r), r * 2, r * 2, 0, 0, 1, 1); const d = cx.getImageData(0, 0, 1, 1).data; if (d[0] + d[1] + d[2] > 60) c = [d[0], d[1], d[2]].map(x => Math.min(1.12, x / 255 * 2 * 1.04 + .03)); } catch (e) {} }
      const m = o.material, n = new THREE.MeshBasicMaterial({ map: m.map, transparent: m.transparent, alphaTest: m.alphaTest, side: m.side, opacity: m.opacity, fog: false, toneMapped: false, polygonOffset: m.polygonOffset, polygonOffsetFactor: m.polygonOffsetFactor, polygonOffsetUnits: m.polygonOffsetUnits }); n.userData = { k: 1, cls: 'paper', tint: new THREE.Color(c[0], c[1], c[2]).multiply(m.color) };
      B3D.mats['paper:' + i] = n; o.userData.batch = true; B3D.papers.push({ o, a: m, b: n }); });
  };
  const _fr = new THREE.Frustum(), _iv = new THREE.Matrix4(), _pm = new THREE.Matrix4(), _one = new THREE.Vector3(1, 1, 1), HOLE = new THREE.Box3(new THREE.Vector3(1.5, 2.7, -6), new THREE.Vector3(3.05, 4.4, -1)); let _pk = '', _pf = -1;
  B3D.peek = () => { const f = renderer.info.render.frame; if (f === _pf) return _pk; _pf = f; const c = camera.position, up = c.y > 4.1, hall = Math.abs(c.x) < 3.2, dy = 2 * (camera.quaternion.w * camera.quaternion.x - camera.quaternion.y * camera.quaternion.z); _pk = '';   // dy > 0 이면 올려다보는 중
    if (Math.abs(c.x) > (up ? 10.1 : 7.6) || c.z > 7.6 || (hall ? c.z > -1 || (up ? dy > .2 || c.x < -2 : dy < -.1) : c.z < -1.1)) return _pk;
    _fr.setFromProjectionMatrix(_pm.multiplyMatrices(camera.projectionMatrix, _iv.compose(c, camera.quaternion, _one).invert())); if (_fr.intersectsBox(HOLE)) _pk = (up ? '1' : '2') + (hall ? 'E' : 'H'); return _pk; };
  // 거울: 방에 처음 들어갈 때 그 자리에서 보이는 방 안을 한 번 찍어 비춰요
  const _c = new THREE.Vector3(); let snap = null;
  function mirrors(inside, up) {
    const st = curEra + (lastK === 'n' ? 'n' : '');
    if (snap) { const { m, i } = snap; if (snap.st !== st) { m.seen = {}; snap = null; return; } m.o.visible = false;
      try { const was = renderer.getRenderTarget(); m.rt.texture.generateMipmaps = i === 5; renderer.setRenderTarget(m.rt, i); renderer.render(scene, m.cam.children[i]); renderer.setRenderTarget(was); } catch (e) {} m.o.visible = true;
      if (++snap.i > 5) { m.mt.envMap = m.rt.texture; m.mt.combine = THREE.MultiplyOperation; m.mt.reflectivity = 1; m.mt.userData.tint.setHex(0xd7dfdc); if (st !== curEra) { const c = m.mt.userData.tint; c.r /= .58; c.g /= .60; c.b /= .74; } m.mt.needsUpdate = true; lastK = ''; snap = null; } return; }
    if (!inside || state.modal) return; const px = camera.position.x, pz = camera.position.z;
    for (const m of B3D.mirrors) {
      const H = m.room[1] === 'H'; if (m.set !== cur[curEra] || (m.room[0] === '2') !== up || (H ? Math.abs(px) > 2.9 || pz > 7 || pz < -5 : m.room[1] === 'W' ? px > -2.6 : px < 2.6) || m.seen[st]) continue;
      m.seen = { [st]: 1 }; const g = m.o.geometry; if (!g.boundingBox) g.computeBoundingBox(); g.boundingBox.getCenter(_c); if (H) _c.z += .14; else _c.x += m.room[1] === 'W' ? (_c.x < -6 ? .12 : -.12) : (_c.x > 6 ? -.12 : .12);
      if (!m.rt) { m.rt = new THREE.WebGLCubeRenderTarget(H ? 512 : 256, { generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter }); m.cam = new THREE.CubeCamera(.1, 60, m.rt); scene.add(m.cam); }
      m.cam.position.copy(_c); m.cam.updateMatrixWorld(true); if (lastK === 'c') { m.seen = {}; return; } snap = { m, i: 0, st }; return;
    }
  }
  return () => {
    if (!B3D.ready) return;
    if (curEra !== lastEra) { lastEra = curEra; eraChange(); lastKey = ''; }
    const c = camera.position, night = typeof NIGHT !== 'undefined' && NIGHT.on, inside = Math.abs(c.x) < 10.1 && c.z > -6.1 && c.z < 7.6 && c.y > -0.5 && c.y < 8.1 && !state.dark, up = c.y > 4.1, hall = Math.abs(c.x) < 3.2;
    // 밖: 창은 안이 비치지 않으니 문이 열려 있을 때만 홀과, 비스듬히 보이는 쪽 방을 그려요
    const f = c.z > 0, dz = f ? c.z - 7.5 : -6 - c.z, sl = f ? .235 : .286, open = !B3D.extOn || (f ? doors.front.cur : doors.back.cur) > .02, side = !B3D.extOn ? 'WHE' : 'H' + (1 + c.x > sl * dz ? 'W' : '') + (1 - c.x > sl * dz ? 'E' : '');
    const pk = inside ? B3D.peek() : '', key = curEra + inside + up + hall + (c.z > 6) + state.dark + (inside ? pk : open + side);
    if (key !== lastKey) {
      lastKey = key;
      for (const n of ['old', 'now']) { const s = B3D.sets[n]; if (!s) continue; const on = n === cur[curEra] && !state.dark && !!active(); s.g.visible = on;
        s.all.forEach(o => { const r = o.userData.room, t = o.userData.tag; let v = on; if (!on) { o.visible = false; return; }
          if (inside) { const lv = r === 'S' ? 0 : +r[0]; v = lv === 0 || lv === (up ? 2 : 1) || (hall && r[1] === 'H') || pk !== '' && r.startsWith(pk); } else v = open && (r === 'S' || r[1] === 'H' || side.includes(r[1]) && (r[0] === '1' || !B3D.extOn));
          if (!inside && r[2] === 'o') v = false;                                    // 창의 바깥 부분은 안에서만 보여요(밖에는 새 바깥 창이 있어요)
          if (curEra === 'y1944' ? t === 'lamp' || t === 'rug' : t === '#war') v = false; o.visible = v || t === 'bdoor'; }); }
    }
    // 밤 · 촛불 장면의 어둡기
    const candle = typeof FX !== 'undefined' && FX.candle && !state.solved[3] && curEra === 'y1919' && inside && !up; const kk = night ? 'n' : candle ? 'c' : 'd';
    if (kk !== lastK) { lastK = kk; const f = night ? [.58, .60, .74] : candle ? [.62, .54, .44] : curEra === 'y1944' ? [.86, .84, .80] : [1, 1, 1];
      for (const id in B3D.mats) { const m = B3D.mats[id], u = m.userData; if (u.cls === 'bulb' || u.cls === 'glow') { m.color.setScalar(u.k * (night ? .5 : 1)); continue; } m.color.setRGB(f[0] * u.k, f[1] * u.k, f[2] * u.k); if (u.tint) m.color.multiply(u.tint); if (u.col) m.color.multiply(u.col); } }
    mirrors(inside, up);
  };
})();
{
  const _se = setEra; setEra = function () { const r = _se.apply(this, arguments); B3D.applyCover(); return r; };
  POST.push(() => B3D.update());
  const one = async n => { try { await B3D.addSet(n, 'room_' + n + '.rbm', 'room_' + n + '_light'); B3D.ready = true; B3D.refresh(); B3D.applyCover(); B3D.update(); return true; }
    catch (e) { console.warn('새 모형을 불러오지 못해 원래 모습으로 진행해요:', n, e && e.message); B3D.dropSet(n); B3D.refresh(); return false; } };
  B3D.job.old = one('old'); B3D.job.now = typeof B3D_NOW !== 'undefined' ? one('now') : Promise.resolve(false);
  Promise.all([B3D.job.old, B3D.job.now]).then(r => { B3D.done = true; if (!r[0] && !r[1]) B3D.failed = true; });
}

/* ---------- 3. 게임 조명을 받는 묶음: 방공호 굴 ---------- */
// 바위 무늬를 세 방향에서 비춰 자연스럽게 섞어요(이음새 없음). 밝기를 높낮이로도 써서 울퉁불퉁하게 보여요
B3D.rocky = (m, scale = .6, gain = 1, grass = null) => { m.onBeforeCompile = s => {
    const tri = `vec3 tW = pow(abs(normalize(vTN)), vec3(6.)); tW /= tW.x + tW.y + tW.z; vec4 tC = texture2D(map, vTP.zy * ${scale.toFixed(3)}) * tW.x + texture2D(map, vTP.xz * ${scale.toFixed(3)}) * tW.y + texture2D(map, vTP.xy * ${scale.toFixed(3)}) * tW.z;`;
    s.vertexShader = s.vertexShader.replace('#include <common>', '#include <common>\nvarying vec3 vTP; varying vec3 vTN;').replace('#include <begin_vertex>', '#include <begin_vertex>\nvTP = position; vTN = normal;');
    s.fragmentShader = s.fragmentShader.replace('#include <common>', '#include <common>\nvarying vec3 vTP; varying vec3 vTN; float vTH;' + (grass ? ' uniform sampler2D grassMap;' : '')).replace('#include <map_fragment>', tri + ' vTH = tC.r; ' + (grass ? 'float gM = smoothstep(.0, .07, vColor.g - vColor.r); vec3 gC = texture2D(grassMap, vTP.xz * .21).rgb * 1.75; tC.rgb = mix(tC.rgb * ' + gain.toFixed(2) + ', gC, gM); diffuseColor *= tC;' : 'diffuseColor *= vec4(tC.rgb * ' + gain.toFixed(2) + ', 1.);'))
      .replace('#include <bumpmap_pars_fragment>', THREE.ShaderChunk.bumpmap_pars_fragment.replace(/vec2 dHdxy_fwd\(\) \{[\s\S]*?return vec2\( dBx, dBy \);\s*\}/, 'vec2 dHdxy_fwd() { return vec2(dFdx(vTH), dFdy(vTH)) * bumpScale; }')); if (grass) s.uniforms.grassMap = { value: grass }; };
  m.customProgramCacheKey = () => 'rocky' + scale + gain + !!grass; return m; };
B3D.litMat = (() => {
  const c = {}; return cls => c[cls] || (c[cls] = (() => { const V = { vertexColors: true };
    switch (cls) {
      case 'rock': return B3D.rocky(new THREE.MeshPhongMaterial({ map: B3D.tex('b3_rock'), bumpMap: B3D.tex('b3_rock'), bumpScale: .06, specular: 0x16130f, shininess: 8, ...V }));
      case 'rockf': return B3D.rocky(new THREE.MeshPhongMaterial({ map: B3D.tex('b3_rock'), bumpMap: B3D.tex('b3_rock'), bumpScale: .035, specular: 0x0c0b09, shininess: 4, ...V }));
      case 'lwood': return new THREE.MeshLambertMaterial({ map: B3D.tex('b3_wood'), ...V });
      case 'lampglass': return new THREE.MeshBasicMaterial({ color: 0xffe9b8, fog: false });
      case 'rockL': return B3D.rocky(new THREE.MeshLambertMaterial({ map: B3D.tex('b3_rock'), color: 0xffffff, ...V }), .7, 1.34);
      case 'stoneL': return B3D.rocky(new THREE.MeshLambertMaterial({ map: B3D.tex('b3_rock'), ...V }), .8, 1.32);
      case 'hill': return B3D.rocky(new THREE.MeshLambertMaterial({ map: B3D.tex('b3_rock'), ...V }), .085, 1.36, B3D.tex('b3_grass'));
      default: return new THREE.MeshLambertMaterial(V);
    } })());
})();
B3D.addLit = async (name, url) => {
  const P = await B3D.parse(await B3D.unpack(url)), g = new THREE.Group(), S = { g, all: [], extra: P.extra, byTag: {} }; g.name = 'b3d-' + name;
  P.meshes.forEach(m => { const o = new THREE.Mesh(m.geo, B3D.litMat(m.cls)); o.userData.batch = true; o.userData.cls = m.cls; o.userData.tag = m.tag; o.raycast = () => {}; o.matrixAutoUpdate = false; S.all.push(o); (S.byTag[m.tag] = S.byTag[m.tag] || []).push(o); g.add(o); });
  g.matrixAutoUpdate = false; g.visible = false; await B3D.maps(S.all); scene.add(g); if (typeof WARM !== 'undefined') WARM.add(S.all); return (B3D.sets[name] = S);
};
{
  const near = (a, b, e = .02) => Math.abs(a - b) < e, cover = [];
  scene.children.forEach(o => { if (!o.isMesh) return; const q = o.geometry.parameters || {}, p = o.position;
    if (o.geometry.type === 'PlaneGeometry' && (o.material === M.rock || o.material === M.rockFloor)) cover.push(o);
    else if (o.geometry.type === 'PlaneGeometry' && p.z < TZ && near(p.y, .03) && (near(q.width, S - .04) || near(q.width, S))) cover.push(o);   // 지금 시대 바닥
    else if (o.geometry.type === 'BoxGeometry' && p.z < TZ && near(p.y, TH - .1) && o.material === M.darkwood && near(q.height, .15)) cover.push(o); });
  cover.forEach(o => B3D.hide(o, ['y1919', 'y1944', 'present'], 'cave'));
  B3D.job.cave = B3D.addLit('cave', 'cave.rbm').then(C => { B3D.applyCover(); let k = '', inT = false;
    // 지금 시대: 줄전구 빛을 미리 구워 둔 색으로(조명 계산 없이) 그려요
    const glow = { rock: B3D.rocky(B3D.basic({ map: B3D.tex('b3_rock'), vertexColors: true })), rockf: B3D.rocky(B3D.basic({ map: B3D.tex('b3_rock'), vertexColors: true })), lwood: B3D.basic({ map: B3D.tex('b3_wood'), vertexColors: true }), plain: B3D.basic({ vertexColors: true }) };
    glow.rock.color.setScalar(1.7); glow.rockf.color.setScalar(1.55); glow.lwood.color.setScalar(1.45); glow.plain.color.setScalar(1.3);
    C.all.forEach(o => { o.userData.c1 = o.geometry.attributes.color; });
    POST.push(() => { const c = camera.position, on = curEra !== 'y1919' && c.y < 4.2 && VIEW.S.tun, deep = c.z < TZ + 1 || Math.abs(c.x) < 1.5 + .16 * (c.z - TZ), now = curEra === 'present', key = curEra + on + deep;
      if (key !== k) { k = key; C.g.visible = on; C.all.forEach(o => { const t = o.userData.tag, cl = o.userData.cls; o.visible = t === 'w44' ? !now : t === 'wnow' ? now : deep || t !== 'a2' && t !== 'a4'; o.material = now ? glow[cl] || glow.plain : B3D.litMat(cl); o.geometry.setAttribute('color', now && o.geometry.userData.c2 ? o.geometry.userData.c2 : o.userData.c1); }); }
      if (on && !now) { B3D.litMat('rock').color.copy(M.rock.color); B3D.litMat('rockf').color.copy(M.rock.color); }
      const it = now && player.lv === 1 && c.z < TZ - .3 && Math.abs(c.x) < 14.5; if (it) { hemi.intensity = .5; hemi.color.setHex(0xffc48a); hemi.groundColor.setHex(0x3a2412); amb.intensity = .1; } inT = it; });
    WARM.add(C.all.map(o => ({ material: glow[o.userData.cls] || glow.plain, geometry: o.geometry })));
  }).catch(e => { console.warn('방공호 새 모형을 불러오지 못했어요', e && e.message); B3D.dropSet('cave'); });
}

/* ---------- 3-1. 묶어 그리기 도구 ---------- */
// 여러 물체의 모양을 한 자리(root 기준, 없으면 장면 기준)로 옮겨 하나로 합쳐요. 재질 색은 꼭짓점 색으로 칠해요
const fuseGeo = (list, root, uv) => {
  const inv = new THREE.Matrix4(), M = new THREE.Matrix4(), nm = new THREE.Matrix3(), v = new THREE.Vector3(); if (root) { root.updateWorldMatrix(true, false); inv.copy(root.matrixWorld).invert(); }
  let nv = 0, ni = 0; list.forEach(o => { const g = o.geometry; nv += g.attributes.position.count; ni += g.index ? g.index.count : g.attributes.position.count; });
  const P = new Float32Array(nv * 3), N = new Int8Array(nv * 4), C = new Uint8Array(nv * 4), U = uv ? new Float32Array(nv * 2) : null, I = nv > 65535 ? new Uint32Array(ni) : new Uint16Array(ni); let a = 0, b = 0;
  list.forEach(o => { const g = o.geometry, A = g.attributes, n = A.position.count, c = o.material.color, k = A.color, kd = k && k.normalized ? 1 / 255 : 1, nd = A.normal.normalized ? 1 / 127 : 1; o.updateWorldMatrix(true, false); M.multiplyMatrices(inv, o.matrixWorld); nm.getNormalMatrix(M); const flip = M.determinant() < 0;
    for (let i = 0; i < n; i++) { v.set(A.position.getX(i), A.position.getY(i), A.position.getZ(i)).applyMatrix4(M); P[(a + i) * 3] = v.x; P[(a + i) * 3 + 1] = v.y; P[(a + i) * 3 + 2] = v.z; v.set(A.normal.getX(i) * nd, A.normal.getY(i) * nd, A.normal.getZ(i) * nd).applyMatrix3(nm).normalize(); N[(a + i) * 4] = v.x * 127; N[(a + i) * 4 + 1] = v.y * 127; N[(a + i) * 4 + 2] = v.z * 127;
      C[(a + i) * 4] = Math.min(255, Math.round(255 * c.r * (k ? k.getX(i) * kd : 1))); C[(a + i) * 4 + 1] = Math.min(255, Math.round(255 * c.g * (k ? k.getY(i) * kd : 1))); C[(a + i) * 4 + 2] = Math.min(255, Math.round(255 * c.b * (k ? k.getZ(i) * kd : 1))); if (U) { U[(a + i) * 2] = A.uv.getX(i); U[(a + i) * 2 + 1] = A.uv.getY(i); } }
    const m = g.index ? g.index.count : n; for (let i = 0; i < m; i += 3) { const x = g.index ? g.index.getX(i) : i, y = g.index ? g.index.getX(i + 1) : i + 1, z = g.index ? g.index.getX(i + 2) : i + 2; I[b++] = a + x; I[b++] = a + (flip ? z : y); I[b++] = a + (flip ? y : z); } a += n; });
  const four = q => new THREE.InterleavedBufferAttribute(new THREE.InterleavedBuffer(q, 4), 3, 0, true), g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(P, 3)); g.setAttribute('normal', four(N)); g.setAttribute('color', four(C)); if (U) g.setAttribute('uv', new THREE.BufferAttribute(U, 2)); g.setIndex(new THREE.BufferAttribute(I, 1)); g.computeBoundingSphere(); return g;
};
// 사람들 한꺼번에 그리기: 부품 하나하나는 누르기 판정용으로 두고, 화면에는 같은 부품끼리 묶어 한 번에 그려요. 멀리 있으면 가벼운 모양으로
const CROWD = (() => {
  const HID = 1 << 30, kinds = new Map(), figs = [], c = new THREE.Vector3(), eye = new THREE.Vector3(), sp = new THREE.Sphere(c, 1.5), fr = new THREE.Frustum(), pm = new THREE.Matrix4(), skin = new THREE.MeshLambertMaterial({ vertexColors: true }), face = new THREE.MeshLambertMaterial({ vertexColors: true });
  const grow = (K, n) => { const was = K.im, im = K.im = new THREE.InstancedMesh(K.geo, K.mat, n); im.instanceColor = new THREE.InstancedBufferAttribute(new Float32Array(n * 3), 3); K.cap = n; im.frustumCulled = false; im.matrixAutoUpdate = false; im.raycast = () => {}; im.castShadow = true; im.userData.batch = true; im.name = 'b3d-crowd'; im.count = 0; im.visible = false; if (was) { im.instanceMatrix.array.set(was.instanceMatrix.array); im.instanceColor.array.set(was.instanceColor.array); scene.remove(was); was.dispose(); } scene.add(im); };
  const kind = (key, geo, mat) => { let K = kinds.get(key); if (!K) kinds.set(key, K = { geo, mat, n: 0, cap: 0, im: null }); return K; };
  const put = (K, q) => { if (K.n >= K.cap) grow(K, Math.max(8, K.cap * 2)); q.o.matrixWorld.toArray(K.im.instanceMatrix.array, K.n * 16); K.im.instanceColor.array.set(q.c, K.n * 3); K.n++; };
  return { kinds, figs, face, skin,
    add(F, o, k, geo, low, color, mat) { if (!F.parts) { F.parts = []; figs.push(F); } F.parts.push({ o, near: kind(k, geo, mat || skin), far: low ? kind(k + '~', low, mat || skin) : null, c: [color.r, color.g, color.b] }); o.userData.batch = true; },
    // 단추 · 허리띠처럼 작은 부품: 모양이 같으면 같은 묶음으로
    keep(F, o) { const p = o.geometry.parameters; if (!p || !o.material.isMeshLambertMaterial || o.material.transparent || o.material.map) return; const k = o.geometry.type + JSON.stringify(p); let g = kinds.has(k) ? kinds.get(k).geo : null; if (!g) { g = o.geometry.clone(); const n = g.attributes.position.count; g.setAttribute('color', new THREE.InterleavedBufferAttribute(new THREE.InterleavedBuffer(new Uint8Array(n * 4).fill(255), 4), 3, 0, true)); } this.add(F, o, k, g, null, o.material.color); },
    draw() { fr.setFromProjectionMatrix(pm.multiplyMatrices(camera.projectionMatrix, camera.matrixWorldInverse)); eye.setFromMatrixPosition(camera.matrixWorld); kinds.forEach(K => { K.n = 0; });
      for (const F of figs) { let on = true; for (let p = F.g; p && on; p = p.parent) on = p.visible; c.setFromMatrixPosition(F.g.matrixWorld); c.y += .9; on = on && fr.intersectsSphere(sp) && VIEW.sees(VIEW.point(c)); const far = on && c.distanceToSquared(eye) > 260;
        for (const q of F.parts) { const L = q.o.layers; if (L.mask & 1) { L.mask = L.mask & ~1 | HID; LAYV.v++; } if (on && L.mask & HID && q.o.visible) put(far && q.far || q.near, q); } }
      kinds.forEach(K => { const im = K.im; if (!im) return; im.count = K.n; im.visible = K.n > 0; if (K.n) { im.instanceMatrix.needsUpdate = true; im.instanceColor.needsUpdate = true; } }); } };
})();

/* ---------- 4. 인물: 관절은 그대로 두고 부품 모양만 새로 입혀요 ---------- */
B3D.job.people = Promise.all([B3D.addLit('people', 'people.rbm'), NET.LITE ? 0 : B3D.tex('b3_face', false).ready]).then(([S]) => {
  const G = {}; S.all.forEach(o => { G[o.userData.tag] = o.geometry; }); scene.remove(S.g);
  // 얼굴 그림: 왼쪽 반은 남자, 오른쪽 반은 여자
  for (const [k, off] of [['head', 0], ['headf', .5], ['head~', 0], ['headf~', .5]]) { if (!G[k]) continue; const u = G[k].attributes.uv; for (let i = 0; i < u.count; i++) u.setX(i, off + u.getX(i) * .5); u.needsUpdate = true; }
  const faceT = B3D.tex('b3_face', false); CROWD.face.map = faceT; const mc = new Map(), skinM = new Map();
  const mat = m => { const k = m.color.getHex() + (m.transparent ? 't' : ''); if (!mc.has(k)) mc.set(k, new THREE.MeshLambertMaterial({ color: m.color.clone(), vertexColors: true, transparent: m.transparent, opacity: m.opacity })); return mc.get(k); };
  const col = h => { const k = 'c' + h; if (!mc.has(k)) mc.set(k, new THREE.MeshLambertMaterial({ color: h, vertexColors: true })); return mc.get(k); };
  const face = m => { const k = m.color.getHex(); if (!skinM.has(k)) skinM.set(k, new THREE.MeshLambertMaterial({ color: m.color.clone(), map: faceT, vertexColors: true })); return skinM.get(k); };
  B3D.dress = F => {
    const { g, o, old } = F; if (F.done || !g.userData.legs || (typeof BILL !== 'undefined' && BILL.some(b => b.fig === g))) return; F.done = true;   // 그림 인물은 그림 그대로
    const flat = old.every(m => m.material === old[0].material) ? old[0].material : null;            // 그림자 인물처럼 한 재질이면 그대로
    old.forEach(m => { if (!m.userData.figKeep) m.visible = false; else if (!flat && m.visible) CROWD.keep(F, m); });
    const add = (k, m, par, x = 0, y = 0, z = 0, s = 1) => { const q = new THREE.Mesh(G[k], flat || m); q.position.set(x, y, z); if (s !== 1) q.scale.setScalar(s); q.userData.fig = 1; q.castShadow = old[0].castShadow; const iid = old[0].userData.iid; if (iid) q.userData.iid = iid; q.layers.mask = old[0].layers.mask; par.add(q); if (!flat && !m.transparent) CROWD.add(F, q, k, G[k], G[k + '~'], m.color, m.map ? CROWD.face : null); return q; };
    const uni = !!(o.buttons || o.hat === 'cap' || o.hat === 'fedora') && !o.coat && !o.skirt, fem = !!(o.skirt || o.bun || o.braid), top = mat(F.top), bot = mat(F.bottom), slv = mat(F.sleeve), skin = mat(F.skin), hair = mat(F.hair), H = 1.632, K = 1.04;
    add(uni ? 't_uni' : o.coat ? 't_coat' : o.skirt ? 't_jeof' : 't_jeo', top, g);
    if (o.skirt) add('skirt', bot, g); else add(uni ? 'hip' : 'hipb', bot, g);
    add(fem ? 'headf' : 'head', face(F.skin), g, 0, H, 0, K); add(fem ? 'hairf' : 'hair', hair, g, 0, H, 0, K);
    if (o.bun) add('bun', hair, g, 0, 1.585, -.128); if (o.braid) add('braid', hair, g, 0, 1.36, -.128);
    if (o.band) add('band', col(0xf1ece0), g, 0, 1.684, 0, K);
    if (o.hat === 'cap') { add('cap', col(0x1c2230), g, 0, 1.72, 0, K); add('capband', col(0x8c1f19), g, 0, 1.72, 0, K); add('badge', col(0xe0b65a), g, 0, 1.728, .002, K); }
    if (o.hat === 'fedora') add('fedora', col(0x2a2420), g, 0, 1.72, 0, K); if (o.hat === 'gat') add('gat', col(0x16130f), g, 0, 1.732, 0, K);
    g.userData.legs.forEach(hip => { const kn = hip.userData.knee; if (o.skirt) { add('shin', col(0xf1ece0), kn); add('shoeb', mat(F.shoe), kn, 0, -.425, 0); return; }
      add(uni ? 'thigh' : 'thighb', bot, hip); add(uni ? (o.hat === 'cap' ? 'shinw' : 'shin') : 'shinb', bot, kn); add(uni ? 'shoe' : 'shoeb', mat(F.shoe), kn, 0, -.425, 0); });
    g.userData.arms.forEach((sh, i) => { const el = sh.userData.elbow; sh.position.x = Math.sign(sh.position.x) * .192; sh.position.y = 1.4; add(uni ? 'uparm' : 'uparmb', slv, sh); add(uni ? 'farm' : 'farmb', slv, el); add(i ? 'handr' : 'handl', skin, el, 0, -.275, 0); });
  };
  FIGS.forEach(B3D.dress); const _mf = window.makeFigure; if (_mf) window.makeFigure = function () { const g = _mf.apply(this, arguments); B3D.dress(FIGS[FIGS.length - 1]); return g; };
  // 방공호 조각상
  (window.MX_BUNKER_STATUES || []).forEach(f => { const k = 's_' + f.userData.pose; if (!G[k]) return; const m0 = f.children[0].material; f.children.forEach(c => { c.visible = false; }); const q = new THREE.Mesh(G[k], m0.isMeshPhongMaterial ? Object.assign(m0.clone(), { vertexColors: true }) : mat(m0)); q.layers.mask = f.children[0].layers.mask; f.add(q); });
  setEra(curEra); WARM.add([null, CROWD.face].map(m => { const i = new THREE.InstancedMesh(G.head, m || CROWD.skin, 1); i.instanceColor = new THREE.InstancedBufferAttribute(new Float32Array(3), 3); return i; }));
}).catch(e => console.warn('인물 새 모형을 불러오지 못했어요', e && e.message));

/* ---------- 5. 뒤뜰: 유달산 능선 · 돌 축대 · 바위 · 봉안전 · 잔디 ---------- */
{
  const near = (a, b, e = .03) => Math.abs(a - b) < e, OLD = ['y1919', 'y1944'], ALL = ['y1919', 'y1944', 'present'], cover = [], rocks = [];
  if (!NET.LITE) B3D.job.grass = B3D.tex('b3_grass').ready.then(im => { if (im.image.getContext) return; const t = im.clone(); t.wrapS = t.wrapT = THREE.RepeatWrapping; t.repeat.set(30, 26); t.needsUpdate = true; M.grass.map = t; M.grass.needsUpdate = true; });
  scene.children.forEach(o => { if (!o.isMesh) return; const g = o.geometry, q = g.parameters || {}, p = o.position;
    if (g.type === 'PlaneGeometry' && q.width === 180 && q.height === 90) cover.push([o, ALL]);
    else if (g.type === 'BoxGeometry' && near(p.z, TZ - .6) && near(q.depth, 1.2) && Math.abs(p.x) < 14.6) cover.push([o, ALL]);
    else if (g.type === 'PlaneGeometry' && near(p.z, TZ + .02) && near(q.width, 9) && near(q.height, 3.4)) cover.push([o, ALL]);
    else if (g.type === 'BoxGeometry' && near(q.width, 2.6) && near(q.height, 2.8) && near(q.depth, .5) && Math.abs(p.x) < .1) cover.push([o, ['y1919']]);   // 방공호를 파기 전의 막힌 축대
    else if (g.type === 'IcosahedronGeometry' && q.detail === 0 && q.radius > .25) rocks.push(o); });
  const bg = interactables.bongan && interactables.bongan.obj; if (bg) bg.children.forEach(o => { if (o.isMesh) cover.push([o, OLD]); });
  scene.children.forEach(o => { if (o.isGroup && near(o.position.x, 6.5) && near(o.position.z, -13.3) && near(o.position.y, .85)) o.traverse(c => c.isMesh && cover.push([c, OLD])); });
  const lamps = scene.children.filter(o => o.isGroup && o.children.length === 4 && o.children.some(c => c.geometry && c.geometry.type === 'CylinderGeometry' && near(c.geometry.parameters.height, 3.2) && near(c.geometry.parameters.radiusTop, .07, .001)));
  lamps.forEach(g => g.children.forEach(o => cover.push([o, ALL])));
  cover.forEach(([o, e]) => B3D.hide(o, e, 'yard'));
  B3D.job.yard = Promise.all([B3D.addLit('yard', 'yard.rbm'), NET.LITE ? 0 : B3D.tex('b3_grass').ready]).then(([Y]) => { let k = ''; B3D.applyCover();
    const B = [0, 1, 2, 3].map(i => Y.byTag['b' + i][0]); B.forEach(o => Y.g.remove(o)); Y.all = Y.all.filter(o => !B.includes(o));
    // 가로등: 자리는 그대로, 가는 무쇠 기둥과 유리 등으로
    const LP = Y.byTag.lamp || []; LP.forEach(o => Y.g.remove(o)); Y.all = Y.all.filter(o => !LP.includes(o)); lamps.forEach(g => g.updateWorldMatrix(true, false)); LP.forEach(o => { const m = new THREE.Mesh(fuseGeo(lamps.map(g => ({ geometry: o.geometry, material: { color: new THREE.Color(1, 1, 1) }, matrixWorld: g.matrixWorld, updateWorldMatrix() {} }))), o.material); m.castShadow = o.material !== B3D.litMat('lampglass'); m.receiveShadow = true; m.userData.batch = true; m.raycast = () => {}; scene.add(m); });
    const rl = B3D.litMat('rockL'); rocks.forEach((o, i) => { const r = o.geometry.parameters.radius, g = B[i % 4].geometry.clone(), a = g.attributes.position; for (let v = 0; v < a.array.length; v++) a.array[v] *= r; a.needsUpdate = true; g.computeBoundingSphere(); g.parameters = o.geometry.parameters; o.geometry = g; o.material = rl; });
    { const by = new Map(); rocks.forEach(o => { const k = ERA_REG.map((r, i) => r.objs.includes(o) ? i : -1).filter(i => i >= 0).join(); (by.get(k) || by.set(k, []).get(k)).push(o); }); by.forEach((L, k) => { const m = new THREE.Mesh(fuseGeo(L), rl); m.userData.batch = true; m.raycast = () => {}; m.receiveShadow = true; m.layers.mask = L[0].layers.mask & (1 | 1 << 30) ? 1 : L[0].layers.mask; if (k) k.split(',').forEach(i => ERA_REG[+i].objs.push(m)); scene.add(m); L.forEach(o => B3D.hide(o, ALL, 'yard')); }); B3D.applyCover(); }
    (Y.byTag.hill || []).forEach(o => { o.receiveShadow = true; }); (Y.byTag.shrine || []).forEach(o => { o.position.set(6.5, 0, -13); o.updateMatrix(); o.castShadow = o.receiveShadow = true; }); ['wL_old', 'wL_now', 'wR_old', 'wR_now', 'wC', 'w19'].forEach(t => (Y.byTag[t] || []).forEach(o => { o.receiveShadow = true; }));
    POST.push(() => { const now = curEra === 'present', deep = camera.position.z < TZ - 1.5 && camera.position.y < 4, key = curEra + deep + state.dark + NIGHT.on; if (key === k) return; k = key; Y.g.visible = !deep && !state.dark; B3D.litMat('lampglass').color.setHex(NIGHT.on ? 0x4b4c52 : now ? 0xfff0d4 : 0xd3cdbd);
      Y.all.forEach(o => { const t = o.userData.tag; o.visible = t === 'shrine' ? curEra === 'y1944' : t === 'w19' ? curEra === 'y1919' : t === 'wC' ? curEra !== 'y1919' : /_old$/.test(t) ? curEra === 'y1944' : /_now$/.test(t) ? now : true; }); });
  }).catch(e => { console.warn('뒤뜰 새 모형을 불러오지 못했어요', e && e.message); B3D.dropSet('yard'); });
}

/* ---------- 6. 건물 모형 돌려 보기 ---------- */
const MV = (() => {
  if (typeof BLD_CASES === 'undefined' || !BLD_CASES.length) return null;
  const IDX = ['bank', 'toyo', 'gwansa', 'temple', 'honam', 'hall', 'church', 'hanok', 'mission'], ORDER = ['bank', 'toyo', 'gwansa', 'church', 'hanok', 'mission', 'temple', 'honam', 'hall'];
  const css = document.createElement('style'); css.textContent = `
#mv{position:fixed;inset:0;z-index:40;color:#f4efe4;-webkit-user-select:none;user-select:none}
#mv[hidden]{display:none}
#mv .mvPad{position:absolute;inset:0;touch-action:none;cursor:grab}
#mv .mvPad:active{cursor:grabbing}
#mv .mvCard{position:absolute;left:50%;bottom:max(18px,env(safe-area-inset-bottom));transform:translateX(-50%);width:min(680px,calc(100% - 28px));background:rgba(20,18,17,.9);border:1px solid rgba(209,170,94,.4);border-radius:8px;padding:14px 18px 14px}
#mv .mvHd{display:flex;align-items:baseline;gap:12px;flex-wrap:wrap}
#mv .mvHd b{font-size:20px;font-weight:700;word-break:keep-all}
#mv .mvHd i{font-style:normal;font-size:15px;color:#e0bd72;font-variant-numeric:tabular-nums}
#mv p{margin:6px 0 12px;font-size:15px;line-height:1.55;word-break:keep-all;color:#ddd5c6}
#mv .mvBt{display:flex;gap:8px;flex-wrap:wrap}
#mv button{min-height:44px;padding:0 16px;border:1px solid rgba(255,255,255,.22);border-radius:6px;background:transparent;color:#f4efe4;font-size:15px;font-weight:600;white-space:nowrap;-webkit-user-select:none;user-select:none}
#mv button.pri{margin-left:auto;background:#d1aa5e;border-color:#d1aa5e;color:#221a12}
#mv button:active{transform:translateY(1px)}
#mv .mvTip{position:absolute;left:50%;top:max(16px,env(safe-area-inset-top));transform:translateX(-50%);background:rgba(20,18,17,.72);border-radius:20px;padding:8px 16px;font-size:14px;white-space:nowrap;pointer-events:none;transition:opacity .4s}
#mv.moved .mvTip{opacity:0}
body.mvOn #hud,body.mvOn #crosshair,body.mvOn #interact,body.mvOn #near,body.mvOn #joy,body.mvOn #keys{visibility:hidden!important}
@media (max-width:560px){#mv .mvBt button{flex:1 1 30%;padding:0 8px}#mv button.pri{margin-left:0}}`; document.head.appendChild(css);
  const root = document.createElement('div'); root.id = 'mv'; root.hidden = true;
  root.innerHTML = '<div class="mvPad"></div><div class="mvTip">끌어서 돌리기</div><div class="mvCard" role="dialog" aria-label="건물 모형 돌려 보기"><div class="mvHd"><b></b><i></i></div><p></p><div class="mvBt"><button type="button" data-k="prev">이전 모형</button><button type="button" data-k="next">다음 모형</button><button type="button" data-k="in">확대</button><button type="button" data-k="out">축소</button><button type="button" data-k="x" class="pri">닫기</button></div></div>';
  document.body.appendChild(root);
  const Q = s => root.querySelector(s), V = { on: false, id: null, th: 0, vt: 0, pit: .46, dist: 1, mix: 0, auto: true }; let cur = null, parts = [], glass = [];
  const T0 = new THREE.Matrix4(), R0 = new THREE.Matrix4(), T1 = new THREE.Matrix4(), eye = new THREE.Vector3(), tgt = new THREE.Vector3(), q0 = new THREE.Quaternion(), p0 = new THREE.Vector3(), cam2 = new THREE.PerspectiveCamera();
  const spin = a => { if (!cur) return; T0.makeTranslation(cur.x, 0, cur.z); R0.makeRotationY(a); T1.makeTranslation(-cur.x, 0, -cur.z); parts.forEach(o => { o.matrix.copy(T0).multiply(R0).multiply(T1); o.matrixWorldNeedsUpdate = true; }); };
  function pickCase(id) {
    spin(0); glass.forEach(o => { o.visible = true; }); cur = BLD_CASES.find(c => c.id === id); V.id = id; V.th = 0; V.vt = 0; V.auto = true; V.mix = V.on ? .35 : 0; p0.copy(camera.position); q0.copy(camera.quaternion);
    const S = B3D.sets.now; parts = S ? S.all.filter(o => o.userData.tag === '#m' + IDX.indexOf(id)) : []; glass = cur.g.children.filter(o => o.material && o.material.transparent); glass.forEach(o => { o.visible = false; });
    const b = BLD[id]; Q('b').textContent = b.t; Q('i').textContent = b.y; Q('p').textContent = b.d;
  }
  function open(id) { if (state.modal || state.fading || state.mode !== 'play') return; pickCase(id); V.on = true; V.mix = 0; V.dist = 1; V.pit = .46; state.modal = true; joy.x = joy.y = 0; for (const k in keys) keys[k] = false; if (document.pointerLockElement) document.exitPointerLock(); root.hidden = false; root.classList.remove('moved'); document.body.classList.add('mvOn'); sfx.click(); }
  function close() { if (!V.on) return; V.on = false; spin(0); glass.forEach(o => { o.visible = true; }); root.hidden = true; document.body.classList.remove('mvOn'); state.modal = false; }
  const step = d => pickCase(ORDER[(ORDER.indexOf(V.id) + d + ORDER.length) % ORDER.length]);
  root.addEventListener('click', e => { const k = e.target.dataset && e.target.dataset.k; if (!k) return; sfx.click(); if (k === 'x') close(); else if (k === 'prev') step(-1); else if (k === 'next') step(1); else V.dist = Math.max(.62, Math.min(1.45, V.dist * (k === 'in' ? .85 : 1.18))); });
  const pts = new Map(); let pinch = 0; const pad = Q('.mvPad');
  pad.addEventListener('pointerdown', e => { pad.setPointerCapture(e.pointerId); pts.set(e.pointerId, [e.clientX, e.clientY]); V.auto = false; root.classList.add('moved'); });
  pad.addEventListener('pointermove', e => { const p = pts.get(e.pointerId); if (!p) return; const dx = e.clientX - p[0], dy = e.clientY - p[1]; p[0] = e.clientX; p[1] = e.clientY;
    if (pts.size === 2) { const [a, b] = [...pts.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]); if (pinch) V.dist = Math.max(.62, Math.min(1.45, V.dist * pinch / d)); pinch = d; return; }
    V.vt = dx * .011; V.th += V.vt; V.pit = Math.max(.06, Math.min(1.25, V.pit + dy * .006)); });
  const end = e => { pts.delete(e.pointerId); pinch = 0; }; pad.addEventListener('pointerup', end); pad.addEventListener('pointercancel', end);
  pad.addEventListener('wheel', e => { e.preventDefault(); V.dist = Math.max(.62, Math.min(1.45, V.dist * (e.deltaY > 0 ? 1.08 : .93))); }, { passive: false });
  let lt = 0;
  POST.push(() => { const t = performance.now(), dt = Math.min(.05, (t - lt) / 1000); lt = t; if (!V.on) return; if (!state.modal) { close(); return; }
    if (V.auto) V.th += dt * .42; else if (!pts.size) { V.th += V.vt; V.vt *= .93; } spin(V.th); V.mix = Math.min(1, V.mix + dt * 1.9);
    const k = V.mix * V.mix * (3 - 2 * V.mix), asp = innerWidth / innerHeight, d = V.dist * (asp < 1 ? 1.5 : asp < 1.35 ? 1.12 : .98); tgt.set(cur.x, 1.06, cur.z); eye.set(cur.x + Math.sin(cur.ry) * Math.cos(V.pit) * d, 1.06 + Math.sin(V.pit) * d, cur.z + Math.cos(cur.ry) * Math.cos(V.pit) * d); tgt.y -= .13 * d;
    cam2.position.copy(eye); cam2.lookAt(tgt); camera.position.lerpVectors(p0, eye, k); camera.quaternion.slerpQuaternions(q0, cam2.quaternion, k); camera.updateMatrixWorld(true); });
  // 누를 수 있게 등록하고, 진열대 앞에 이름표를 붙여요
  BLD_CASES.forEach(c => { const id = 'mxb_' + c.id; regPick(c.g, id); interactables[id].pos = new THREE.Vector3(c.x, 1.3, c.z); NAMES[id] = BLD[c.id].t + ' 모형';
    const lab = textPlane([{ t: BLD[c.id].t, size: .075, bold: true }], .62, .11, { bg: '#d9cfb8', fg: '#2a211a', border: false }); lab.position.set(0, .60, .353); c.g.add(lab); lab.userData.iid = id; });
  const _ui = useInteract; useInteract = function (id) { if (typeof id === 'string' && id.startsWith('mxb_') && curEra === 'present') { open(id.slice(4)); return; } return _ui.apply(this, arguments); };
  setEra(curEra);
  return { open, close, V };
})();

/* ---------- 6. 1관 바깥 모습 ---------- */
{
  // 원래 바깥 물체: 자리와 재질로 찾아 두었다가, 새 모형을 다 받은 뒤에 화면에서만 숨겨요(누르기 · 충돌은 그대로)
  const HID = 1 << 30, HEX = new Set([0x8aa597, 0x8fa3b1, 0xa9c0cc, 0xaebfca, 0xc9cecd, 0xe4e7e5, 0xf2efe8, 0xf4f2ee, 0x5a3a28, 0x5a4a3a, 0x3e3e44, 0x3c3d42, 0x7f978b, 0x5a5c62, 0x4a4a4e, 0x5c6670]);
  const PL = [[.7, .7], [1.7, .16], [2.6, .65], [2.8, 3.15], [5.5, .16], [5.2, 2.4], [4.2, 2.1], [2, 3.6], [1.6, 3]], bb = new THREE.Box3(), near = (a, c, e = .012) => Math.abs(a - c) < e, old = [], eraOf = new Map(); ERA_REG.forEach(r => r.objs.forEach(o => o.traverse(c => eraOf.set(c, r.eras))));
  const doorsIn = new Set(); [doors.front, doors.back, doors.seogo].forEach(d => d && ['pivot', 'pR', 'g'].forEach(k => d[k] && d[k].traverse && d[k].traverse(c => doorsIn.add(c)))); scene.updateMatrixWorld(true);
  scene.traverse(o => { if (!o.isMesh || !o.visible || o.userData.iid || doorsIn.has(o) || WALLS.includes(o) || B3D.cover.has(o) || o.userData.cls) return; const e = eraOf.get(o); if (e && e.length < 3) return; for (let t = o; t; t = t.parent) if (t === mxRoot || t.name && t.name.startsWith('b3d')) return;
    const m = Array.isArray(o.material) ? o.material[0] : o.material, q = o.geometry.parameters || {}, T = o.geometry.type; if (!m) return; if (o.isInstancedMesh) { if (T === 'BoxGeometry' && near(q.width, .14) && near(q.height, .16)) old.push(o); return; }
    bb.setFromObject(o); if (bb.isEmpty() || bb.min.x < -11.4 || bb.max.x > 14.8 || bb.min.z < -7.05 || bb.max.z > 11.2 || bb.max.y > 12.2) { if (T === 'CylinderGeometry' && near(q.height, 3.2) && near(q.radiusTop, .25) && near(o.parent.scale.x, 21.4)) old.push(o); return; }
    if (bb.max.y < 8.05 && bb.min.z > -5.9 && bb.min.x > -9.9 && bb.max.x < 9.9 && (bb.max.z < 5.92 || bb.min.x > -2.9 && bb.max.x < 2.9 && bb.max.z < 7.42)) return;   // 방 안 물체는 그대로
    const x = m.color ? m.color.getHex() : 0; let hit = false;
    if (T === 'PlaneGeometry') hit = m === WIN.out || PL.some(p => near(q.width, p[0]) && near(q.height, p[1])) && !!m.map && (q.width !== 1.6 || Math.abs(bb.min.z) > 6.1);
    else if (m === M.trim || m === M.brick || (m.map && m.map === M.brick.map) || HEX.has(x)) hit = true;
    else if (m === M.granite) hit = bb.max.z < 7.9;
    else if (m === M.stone) hit = T === 'BoxGeometry' && near(q.width, 4.2) && q.height < .4;
    else if (T === 'BoxGeometry' && near(q.width, 4) && near(q.height, 2.3) && near(q.depth, 6.6)) hit = true;
    if (hit) old.push(o); });
  old.forEach(o => { o.userData.batch = true; }); B3D.extOld = old;
  const scopeWin = []; if (interactables.window) interactables.window.obj.traverse(c => { if (c.isMesh && c.material === M.trim) { scopeWin.push(c); c.userData.batch = true; } });
  const SUNNY = new THREE.Color(.93, .88, .86), LOOKS = { present: 'now', y1919: 'old', y1944: 'old' }, mats = {}, lights = B3D.extLight = {}; let S = null, last = '';
  const mk = cls => { const f = { fog: true }, V = { vertexColors: true }; let r;
    switch (cls) { case 'L_brick': r = B3D.basic({ map: B3D.tex('b3_brick'), lightMap: lights.now, lightMapIntensity: 2, ...f }); break; case 'brickv': r = B3D.basic({ map: B3D.tex('b3_brick'), ...V, ...f }); break; case 'slate': r = B3D.basic({ map: B3D.tex('b3_slate'), ...V, ...f }); break;
      case 'stone': r = B3D.basic({ map: B3D.tex('b3_stone'), ...V, ...f }); break; case 'glassx': r = B3D.basic({ map: B3D.tex('b3_glass_out', false), ...V, ...f }); break; default: r = B3D.basic({ ...V, ...f }); } return r; };
  // 2층 양 끝 창은 안에서 내다보는 창이라 뚫려 있어요. 밖에서 볼 때만 1층 창의 유리를 올려 끼워요
  const glassUp = (all, g) => { const o = all.find(q => q.userData.cls === 'glassx'); if (!o) return; const s = o.geometry, a = s.attributes, ix = s.index.array, p = a.position, no = new Map(), V = [], I = []; const ok = v => p.getZ(v) > 6 && p.getY(v) < 3.3 && Math.abs(Math.abs(p.getX(v)) - 7.8) < .5;
    for (let i = 0; i < ix.length; i += 3) if (ok(ix[i]) && ok(ix[i + 1]) && ok(ix[i + 2])) for (let j = 0; j < 3; j++) { const v = ix[i + j]; if (!no.has(v)) { no.set(v, V.length); V.push(v); } I.push(no.get(v)); }
    if (!V.length) return; const n = new THREE.BufferGeometry(), col = c => c && new THREE.BufferAttribute(new Uint8Array(V.flatMap(v => [c.getX(v), c.getY(v), c.getZ(v)])), 3, true); n.setAttribute('position', new THREE.Float32BufferAttribute(V.flatMap(v => [p.getX(v), p.getY(v) + 4, p.getZ(v)]), 3)); n.setAttribute('uv', new THREE.Float32BufferAttribute(V.flatMap(v => [a.uv.getX(v), a.uv.getY(v)]), 2)); n.setAttribute('color', col(a.color)); n.userData.c2 = col(s.userData.c2); n.userData.c3 = col(s.userData.c3); n.setIndex(I); n.computeBoundingSphere();
    const m = new THREE.Mesh(n, o.material); Object.assign(m.userData, o.userData, { c1: n.attributes.color, room: 'X' }); m.raycast = () => {}; m.matrixAutoUpdate = false; all.push(m); g.add(m); };
  // 땅에 드리운 그늘(건물 · 나무 · 가로등): 건물 자리만 비운 얇은 판을 잔디 위에 곱해요
  const shade = (() => { const P = (a, c) => new THREE.Vector2(a, -c), sh = new THREE.Shape([P(-20, 23), P(22, 23), P(22, -13), P(-20, -13)]); sh.holes.push(new THREE.Path([P(-10.1, 6.1), P(-3.1, 6.1), P(-3.1, 7.6), P(3.1, 7.6), P(3.1, 6.1), P(10.1, 6.1), P(10.1, -6.1), P(-10.1, -6.1)]));
    const g = new THREE.ShapeGeometry(sh), p = g.attributes.position, u = g.attributes.uv; for (let i = 0; i < p.count; i++) u.setXY(i, (p.getX(i) + 20) / 42, (23 + p.getY(i)) / 36);
    const m = new THREE.Mesh(g, new THREE.MeshBasicMaterial({ transparent: true, blending: THREE.MultiplyBlending, depthWrite: false, fog: false, toneMapped: false, polygonOffset: true, polygonOffsetFactor: 0, polygonOffsetUnits: -3 })); m.rotation.x = -Math.PI / 2; m.position.y = .042; m.renderOrder = -5; m.raycast = () => {}; m.userData.batch = true; m.visible = false; scene.add(m); return m; })(), grounds = {};
  async function start() {
    // 지금 시대의 빛부터 받아 열고, 옛 시대 · 밤의 빛은 들어오는 대로 더해요
    const L = (k, n, box) => { const t = B3D.light(n); if (/ground/.test(n)) { t.generateMipmaps = true; t.minFilter = THREE.LinearMipmapLinearFilter; t.anisotropy = 4; } return t.ready.then(() => { box[k] = t; last = ''; }); };
    const now = Promise.all([L('now', 'ext_light_now', lights), L('now', 'ext_ground_now', grounds)]); B3D.job.extOld = Promise.all([L('old', 'ext_light_old', lights), L('old', 'ext_ground_old', grounds), L('war', 'ext_ground_war', grounds), L('night', 'ext_light_night', lights)]);
    const P = await B3D.parse(await B3D.unpack('ext.rbm')); await now; const g = new THREE.Group(); g.name = 'b3d-ext'; const all = [];
    P.meshes.forEach(m => { const mt = mats[m.cls] || (mats[m.cls] = mk(m.cls)), o = new THREE.Mesh(m.geo, mt); mt.userData = { k: m.cls === 'L_brick' ? 1 : P.cmax, cls: m.cls }; Object.assign(o.userData, { batch: true, room: m.room, cls: m.cls, c1: m.geo.attributes.color }); o.raycast = () => {}; o.matrixAutoUpdate = false; all.push(o); g.add(o); });
    glassUp(all, g); await B3D.maps(all); S = { g, all, k: P.cmax }; g.matrixAutoUpdate = false; scene.add(g); WARM.add(all); B3D.extOn = true; LAYV.v++; old.forEach(o => { if (o.layers.mask & 1) o.layers.mask = (o.layers.mask & ~1) | HID; }); B3D.refresh();
    // 문기둥처럼 따로 서 있는 옛 벽돌도 같은 무늬로
    const im = B3D.tex('b3_brick'), was = M.brick.map; scene.traverse(o => (Array.isArray(o.material) ? o.material : [o.material]).forEach(m => { if (m && m.map === was) { m.map = im; m.bumpMap = null; m.needsUpdate = true; } })); M.brick.map = im; last = '';
  }
  POST.push(() => {
    if (!S) return; const c = camera.position, night = NIGHT.on, inside = Math.abs(c.x) < 10.1 && c.z > -6.1 && c.z < (Math.abs(c.x) < 3.1 ? 7.6 : 6.1) && c.y < 8.1, k = curEra + night + inside + state.dark + sun.castShadow; if (k === last) return; const lk0 = S.lk; last = k;
    const lk = night ? 'night' : LOOKS[curEra]; S.g.visible = !state.dark; S.all.forEach(o => { o.visible = !(inside && o.userData.room === 'X'); });
    LAYV.v++; scopeWin.forEach(o => { const p = B3D.cover.get(o); if (p && p[curEra] && B3D.sets[p[curEra]]) return; if (inside) { if (o.layers.mask & HID) o.layers.mask = (o.layers.mask & ~HID) | 1; } else if (o.layers.mask & 1) o.layers.mask = (o.layers.mask & ~1) | HID; });
    if (lk !== lk0) { S.lk = lk; S.all.forEach(o => { const a = lk === 'now' ? o.userData.c1 : lk === 'old' ? o.geometry.userData.c2 : o.geometry.userData.c3 || o.geometry.userData.c2; if (a) o.geometry.setAttribute('color', a); }); }
    if (mats.L_brick) mats.L_brick.lightMap = lights[lk] || lights.old || lights.now;
    const f = curEra === 'y1944' && !night ? [.90, .90, .89] : [1, 1, 1]; for (const n in mats) { const m = mats[n], q = m.userData.k; m.color.setRGB(f[0] * q, f[1] * q, f[2] * q); if (lk === 'now' && (n === 'L_brick' || n === 'brickv')) m.color.multiply(SUNNY); }
    if (mats.glassx) { const t = B3D.tex(night ? 'b3_glass_night' : curEra === 'y1944' ? 'b3_glass_war' : 'b3_glass_out', false); if (!t.image) t.ready.then(() => { last = ''; }); else if (mats.glassx.map !== t) mats.glassx.map = t; }
    const gm = curEra === 'y1944' && grounds.war || grounds[LOOKS[curEra]] || grounds.now; shade.visible = !state.dark && !night && !sun.castShadow && !!gm; if (shade.visible && shade.material.map !== gm) { shade.material.map = gm; shade.material.needsUpdate = true; }
  });
  B3D.job.ext = start().catch(e => { console.warn('바깥 새 모형을 불러오지 못해 원래 모습으로 진행해요:', e && e.message); B3D.dropSet('ext'); old.forEach(o => { delete o.userData.batch; }); });
}

/* ---------- 7. 뒷문 · 밤 등불 ---------- */
// 뒷문: 빛을 구운 안쪽 면을 돌려 바깥 면으로도 쓰고, 시대마다 안팎 밝기를 따로 맞춰요. 지금 시대에도 같은 문이 달려 있어요
B3D.job.door = B3D.job.old.then(() => {
  const S = B3D.sets.old, L = S ? S.all.filter(o => o.userData.tag === 'bdoor') : [], pv = doors.back.pivot;
  pv.children.forEach(o => { if (o.isMesh) o.raycast = function () { if (doors.back.cur < .3) THREE.Mesh.prototype.raycast.apply(this, arguments); }; });   // 열린 뒤에는 옛 문짝이 누르기를 가로막지 않게
  if (!L.length) { pv.traverse(c => { if (B3D.cover.has(c)) B3D.uncover(c); }); return; }   // 새 문이 없으면 원래 문으로
  S.all = S.all.filter(o => o.userData.tag !== 'bdoor'); const turn = new THREE.Matrix4().makeRotationY(Math.PI).setPosition(0, 0, -12), leaf = [], wing = [[], []], add = (o, s, base) => { o.matrixAutoUpdate = false; o.userData.batch = true; o.raycast = () => {}; scene.add(o); wing[s].push([o, base]); return o; };
  L.forEach(o => { const g = o.geometry, P = g.attributes.position, C = g.attributes.color, ix = g.index.array, k = o.material.userData.k || 1, fr = [[], []], ed = [[], []], sum = [0, 0, 0, 0], seam = new Set(); pv.remove(o); o.parent && o.parent.remove(o);
    for (let i = 0; i < ix.length; i += 3) { const v = [ix[i], ix[i + 1], ix[i + 2]], c = (P.getZ(v[0]) + P.getZ(v[1]) + P.getZ(v[2])) / 3, x = (P.getX(v[0]) + P.getX(v[1]) + P.getX(v[2])) / 3, s = x < 0 ? 0 : 1;
      if (c > -5.955) { fr[s].push(...v); if (C) v.forEach(q => { sum[0] += C.getX(q); sum[1] += C.getY(q); sum[2] += C.getZ(q); sum[3]++; }); } else if (c > -6.045) { ed[s].push(...v); if (Math.abs(x) < .01 || Math.abs(x) > .995) v.forEach(q => seam.add(q)); } }
    // 닫혀 있을 때 서로 맞대고 있어 빛을 못 받은 옆면은 앞면의 평균 빛으로
    if (C && sum[3]) { const a = [0, 1, 2].map(j => sum[j] / sum[3] * .82); [...fr[0], ...fr[1]].forEach(q => seam.delete(q)); seam.forEach(q => C.setXYZ(q, a[0], a[1], a[2])); (C.data || C).needsUpdate = true; }
    const cut = a => { const n = new THREE.BufferGeometry(); for (const q in g.attributes) n.setAttribute(q, g.attributes[q]); n.setIndex(a); n.computeBoundingSphere(); return n; }, inM = o.material.clone(), outM = o.material.clone();
    [0, 1].forEach(s => { leaf.push([add(new THREE.Mesh(cut(fr[s].concat(ed[s])), inM), s, new THREE.Matrix4()), k, 0]); if (fr[1 - s].length) leaf.push([add(new THREE.Mesh(cut(fr[1 - s]), outM), s, turn), k, 1]); }); });
  // 두 짝 사이로 바깥빛이 새지 않게 왼짝 옆면에 얇은 살
  { const m = new THREE.MeshBasicMaterial({ color: 0x2c1a0e, toneMapped: false, fog: false }); add(new THREE.Mesh(new THREE.BoxGeometry(.02, 2.56, .02), m), 0, new THREE.Matrix4().makeTranslation(.001, 1.3, -6)); leaf.push([wing[0][wing[0].length - 1][0], .9, 0, m.color.clone()]); }
  // 문 위 받침 아랫면: 바깥 틀과 안쪽 틀이 같은 높이로 겹쳐 번쩍이지 않게 얇게 덮기
  { const m = new THREE.MeshBasicMaterial({ color: 0x33211a, toneMapped: false, fog: false }), o = new THREE.Mesh(new THREE.BoxGeometry(1.95, .004, .034), m); o.position.set(0, 2.5668, -6.0835); o.raycast = () => {}; o.userData.batch = true; scene.add(o); leaf.push([o, .9, 1, m.color.clone()]); }
  const TONE = { present: [[1.5, 1.95, 2.6], [1.2, 1.6, 2.2]], y1919: [[1, 1, 1], [1.7, 1.55, 1.4]], y1944: [[.86, .84, .8], [1.55, 1.45, 1.35]], night: [[.5, .5, .62], [1.95, 1.36, .86]] }, T = new THREE.Matrix4(), R = new THREE.Matrix4(), B = new THREE.Matrix4(), LOWER = new THREE.Matrix4().makeScale(1, .998, 1); let last = '', was = -1;
  POST.push(() => { const c = doors.back.cur;
    if (Math.abs(c - was) > 1e-4) { was = c; wing.forEach((w, s) => { const hx = s ? .999 : -.999, hz = -5.93; T.makeTranslation(hx, 0, hz); R.makeRotationY(s ? c : -c); B.makeTranslation(-hx, 0, -hz); T.multiply(R).multiply(B).multiply(LOWER); w.forEach(([o, b]) => { o.matrix.copy(T).multiply(b); o.matrixWorldNeedsUpdate = true; }); }); }
    const q = NIGHT.on ? Math.round(Math.min(1, c / 1.5) * 20) / 20 : 0, key = curEra + NIGHT.on + state.dark + B3D.shellEras.length + '/' + q; if (key === last) return; last = key; const on = !state.dark && B3D.shellEras.includes(curEra), t = NIGHT.on ? TONE.night : TONE[curEra];
    leaf.forEach(([m, k0, s, b]) => { const k = s && !b ? k0 * (1 - .66 * q) : k0; m.visible = on; m.material.color.setRGB(t[s][0] * k, t[s][1] * k, t[s][2] * k); if (b) m.material.color.multiply(b); }); });   // 밤에 문이 안으로 열리면 바깥 등불에서 멀어지고 비껴 서므로 그만큼 어둡게
}).catch(e => console.warn('뒷문', e && e.message));
// 밤 등불: 네모 상자 대신 유리 등으로 바꾸고, 바닥과 뒷문 둘레에 은은한 불빛을 깔아요
{
  const iron = new THREE.MeshLambertMaterial({ color: 0x2b2824 }), warm = canvasTex(64, 64, (g, w, h) => { const r = g.createLinearGradient(0, 0, 0, h); r.addColorStop(0, '#f2a54a'); r.addColorStop(.45, '#fff3cf'); r.addColorStop(1, '#f0a044'); g.fillStyle = r; g.fillRect(0, 0, w, h); });
  const pool = canvasTex(128, 128, (g, w, h) => { const r = g.createRadialGradient(64, 64, 0, 64, 64, 64); r.addColorStop(0, 'rgb(190,122,52)'); r.addColorStop(.35, 'rgb(96,58,24)'); r.addColorStop(.7, 'rgb(26,15,6)'); r.addColorStop(1, 'rgb(0,0,0)'); g.fillStyle = r; g.fillRect(0, 0, w, h); });
  const glass = new THREE.MeshBasicMaterial({ map: warm, fog: false }), light = o => new THREE.MeshBasicMaterial(Object.assign({ map: pool, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, fog: false }, o));
  const M1 = (geo, m, x, y, z, p) => { const o = new THREE.Mesh(geo, m); o.position.set(x, y, z); o.raycast = () => {}; o.userData.batch = true; p.add(o); return o; };
  LAMPS.forEach((l, k) => { l.g.children.forEach(o => { o.visible = false; o.userData.batch = true; }); const h = new THREE.Group(); l.g.add(h);
    if (k === 3) h.position.set(0, 3.0, .56); else { h.position.y = 2.08; M1(new THREE.CylinderGeometry(.026, .038, 1.9, 8), iron, 0, .95, 0, l.g); M1(new THREE.CylinderGeometry(.06, .09, .16, 8), iron, 0, .08, 0, l.g); M1(new THREE.TorusGeometry(.04, .012, 5, 10), iron, 0, 1.5, 0, l.g).rotation.x = Math.PI / 2; }
    M1(new THREE.CylinderGeometry(.115, .08, .26, 6), glass, 0, 0, 0, h); M1(new THREE.CylinderGeometry(.085, .06, .03, 6), iron, 0, -.145, 0, h); M1(new THREE.CylinderGeometry(.135, .135, .022, 6), iron, 0, .14, 0, h); M1(new THREE.ConeGeometry(.15, .12, 6), iron, 0, .21, 0, h); M1(new THREE.SphereGeometry(.02, 8, 6), iron, 0, .285, 0, h);
    for (let i = 0; i < 6; i++) { const a = i * Math.PI / 3, b = M1(new THREE.CylinderGeometry(.007, .007, .27, 4), iron, Math.sin(a) * .0995, 0, Math.cos(a) * .0995, h); b.rotation.set(Math.cos(a) * .134, 0, -Math.sin(a) * .134); }
    if (k === 3) { M1(new THREE.BoxGeometry(.026, .026, .36), iron, 0, .31, .14, h); M1(new THREE.BoxGeometry(.1, .2, .03), iron, 0, .27, .31, h); const w = M1(new THREE.PlaneGeometry(6.4, 5.4), light(), 0, -.35, .20, h); w.rotation.y = Math.PI; }
    const d = M1(new THREE.CircleGeometry(2.7, 28), light({ opacity: k === 3 ? .55 : .8 }), 0, k === 3 ? .052 : .05, k === 3 ? .1 : 0, l.g); d.rotation.x = -Math.PI / 2; d.renderOrder = -4; });
  // 순사 등불의 빛줄기는 멀어질수록 옅어지게
  const g = GL.beam.geometry, p = g.attributes.position, c = new Float32Array(p.count * 3); for (let i = 0; i < p.count; i++) c.fill(Math.max(0, 1 - Math.abs(p.getZ(i)) / 5.2) ** 1.4 * 1.5, i * 3, i * 3 + 3); g.setAttribute('color', new THREE.BufferAttribute(c, 3)); GL.beam.material.vertexColors = true; GL.beam.material.needsUpdate = true;
}

// 건물 뒤편 실외기: 앞면에 팬과 창살을 그려 넣어요
{
  const face = canvasTex(320, 282, (g, w, h) => {
    const cx = w * .41, cy = h * .5, R = h * .415, C = (r, c) => { g.fillStyle = c; g.beginPath(); g.arc(cx, cy, r, 0, 7); g.fill(); };
    const bg = g.createLinearGradient(0, 0, 0, h); bg.addColorStop(0, '#eceeef'); bg.addColorStop(1, '#d3d7da'); g.fillStyle = bg; g.fillRect(0, 0, w, h);
    g.strokeStyle = '#b4babe'; g.lineWidth = 2; g.strokeRect(5, 5, w - 10, h - 16); g.beginPath(); g.moveTo(w * .815, 6); g.lineTo(w * .815, h - 12); g.stroke();
    C(R + 6, '#c6cbce'); const f = g.createRadialGradient(cx, cy, R * .1, cx, cy, R); f.addColorStop(0, '#454b50'); f.addColorStop(1, '#1d2124'); C(R, f);
    g.fillStyle = 'rgba(112,120,126,.85)'; for (let i = 0; i < 3; i++) { g.save(); g.translate(cx, cy); g.rotate(i * 2.094 + .4); g.beginPath(); g.moveTo(R * .12, 0); g.bezierCurveTo(R * .3, -R * .55, R * .75, -R * .68, R * .93, -R * .22); g.bezierCurveTo(R * .8, R * .12, R * .4, R * .22, R * .1, R * .1); g.fill(); g.restore(); }
    g.strokeStyle = 'rgba(226,230,232,.88)'; g.lineWidth = 1.7; for (let r = .2; r < 1; r += .1) { g.beginPath(); g.arc(cx, cy, R * r, 0, 7); g.stroke(); } g.lineWidth = 2.6; for (let i = 0; i < 8; i++) { const a = i * Math.PI / 4; g.beginPath(); g.moveTo(cx + Math.cos(a) * R * .16, cy + Math.sin(a) * R * .16); g.lineTo(cx + Math.cos(a) * R, cy + Math.sin(a) * R); g.stroke(); }
    C(R * .17, '#d5d9dc'); g.strokeStyle = '#a9afb3'; g.lineWidth = 2; for (let i = 0; i < 7; i++) { g.beginPath(); g.moveTo(w * .85, h * (.2 + i * .035)); g.lineTo(w * .95, h * (.2 + i * .035)); g.stroke(); }
    g.fillStyle = '#f7f8f8'; g.fillRect(w * .85, h * .58, w * .1, h * .13); g.fillStyle = '#9ba2a7'; for (let i = 0; i < 4; i++) g.fillRect(w * .862, h * (.6 + i * .025), w * (i === 3 ? .04 : .075), 1.6); g.fillStyle = '#8d9398'; g.fillRect(0, h - 9, w, 9); });
  const m = new THREE.MeshLambertMaterial({ map: face }), near = (a, c) => Math.abs(a - c) < .01;
  scene.children.forEach(o => { const q = o.isMesh && o.geometry.type === 'CircleGeometry' && o.geometry.parameters; if (!q || !near(q.radius, .26) || !near(o.position.z, -6.7)) return; o.geometry = new THREE.PlaneGeometry(.846, .746); o.position.y -= .02; o.position.z = -6.6975; o.material = m; });
}

// 넓은 화면의 첫 화면에서는 1관이 글에 가리지 않게 오른쪽으로 옮겨 보여요
{ let was = false; POST.push(() => { const on = state.mode === 'orbit' && !$('startScreen').hidden && innerWidth >= 900 && innerWidth / innerHeight >= 1.25; if (on) { camera.setViewOffset(innerWidth, innerHeight, -Math.round(innerWidth * .2), 0, innerWidth, innerHeight); was = true; } else if (was) { camera.clearViewOffset(); was = false; } }); }

/* ---------- 6-2. 자리 바로잡기: 새 모형과 어긋나거나 겹치던 원래 물체들 ---------- */
{
  const near = (a, b, e = .02) => Math.abs(a - b) < e, gp = o => o.geometry && o.geometry.parameters || {}, OLD = ['y1919', 'y1944'], WAR = ['y1944'], NOW = ['present'], ALL = OLD.concat(NOW), hex = o => o.material && o.material.color ? o.material.color.getHex() : -1;
  const text = o => o.isMesh && o.geometry.type === 'PlaneGeometry' && o.material.map, box = (w, h, d, c, x, y, z, eras) => { const m = new THREE.Mesh(new THREE.BoxGeometry(w, h, d), new THREE.MeshLambertMaterial({ color: c })); m.position.set(x, y, z); m.raycast = () => {}; scene.add(m); regEra(m, eras); return m; };
  // 괘종시계 바늘: 숫자판 앞에, 테두리 안쪽 길이로
  { const shape = P => { const s = new THREE.Shape(); P.forEach(([x, y], i) => i ? s.lineTo(x, y) : s.moveTo(x, y)); return new THREE.ShapeGeometry(s); }, set = (g, P, z) => g.children.forEach(c => { c.geometry = shape(P); c.position.set(0, 0, z); });
    clockHands.position.set(-9.4575, 1.765, 5.4); set(minH, [[-.0035, -.032], [.0035, -.032], [.0048, .05], [.0036, .112], [0, .143], [-.0036, .112], [-.0048, .05]], .0036); set(hrH, [[-.005, -.024], [.005, -.024], [.0062, .045], [.0095, .066], [0, .098], [-.0095, .066], [-.0062, .045]], .0016);
    clockHands.children.forEach(c => { if (c.isMesh) { c.position.z = .0052; c.scale.setScalar(.8); } }); }
  // 2층 창문: 새 창과 전시 가벽이 있으니 누르기 판정용으로만
  if (interactables.window) B3D.hide(interactables.window.obj, ALL);
  // 표지판 뒤판
  box(1.27, .36, .012, 0x3a2618, 6.8, 1.345, 4.4085, OLD); { const m = box(.013, .36, .87, 0x3a2618, 1.7755, 4.52, -3.1, ALL); m.userData.batch = true; }
  // 계단 앞 줄: 한쪽은 둥근 놋쇠 기둥, 문틀에 파묻히던 쪽은 문틀에 단 놋쇠 걸쇠로
  { const br = new THREE.MeshPhongMaterial({ color: 0x8c6d34, specular: 0x5c4a28, shininess: 36 }), spin = (P, n) => new THREE.LatheGeometry(P.map(p => new THREE.Vector2(p[0], p[1])), n);
    doors.rope.children.forEach(o => { const q = gp(o); if (!o.geometry) return; if (o.geometry.type === 'BoxGeometry' && near(q.height, .9)) { o.material = br; if (o.position.z < -5.1) o.geometry = spin([[0, -.42], [.135, -.42], [.135, -.405], [.05, -.38], [.022, -.36], [.02, .33], [.032, .345], [.032, .375], [.018, .39], [.034, .425], [.03, .455], [0, .47]], 18); else { o.geometry = spin([[0, 0], [.046, 0], [.046, .007], [.02, .013], [.016, .038], [.036, .044], [.036, .062], [0, .066]], 16); o.rotation.x = -Math.PI / 2; o.position.set(4.0, .8, -4.654); } }
      else if (o.geometry.type === 'CylinderGeometry') { o.scale.set(.75, .885, .75); o.position.z = -5.15; } }); }
  // 벽보 · 게시판을 벽에 붙이고, 1944년 소품은 새 모형으로
  const G44 = scene.children.find(o => o.isGroup && o.children.some(c => near(gp(c).radiusTop, .006, .0005) && near(gp(c).height, .9)) && o.children.some(text));
  if (G44) G44.children.forEach(c => { if (!text(c)) { B3D.hide(c, WAR); return; } const p = c.position; if (near(gp(c).width, .36)) p.set(-2.8425, 1.33, -2.16); else if (Math.abs(p.x) > 9) p.x = Math.sign(p.x) * 9.8425; else if (near(p.x, -3.18, .01)) p.x = -3.1575; else p.x = Math.sign(p.x) * 2.8425; });
  scene.children.forEach(o => { const p = o.position, q = gp(o);
    if (o.isMesh && near(q.radiusTop, .13, .001) && near(q.radiusBottom, .1, .001) && near(q.height, .26, .001) && hex(o) === 0x8a2a20) B3D.hide(o, WAR);
    else if (text(o) && near(q.width, .16, .001) && near(q.height, .08, .001)) { o.geometry = new THREE.CylinderGeometry(.1235, .1145, .08, 10, 1, true, -.6, 1.2); p.y += p.y < 2 ? .03 : 0; p.z -= .14; }   // 양동이 이름표: 둥근 면을 따라 감아요
    else if (text(o) && near(p.x, 2.84, .005) && near(p.z, 3.8)) p.x = 2.8425;
    else if (o.isGroup && near(p.x, 8.6) && near(p.z, -4.4)) o.children.forEach(c => { if (text(c)) c.position.set(0, .235, .2275); else B3D.hide(c, WAR); });
    else if (o.isGroup && near(p.z, 9.4) && (near(p.x, -4.6) || near(p.x, 2.9))) { o.userData.bags = 1; B3D.hide(o, WAR); }
    // 유리장: 비석 끝까지 덮어요
    });
  mxRoot.traverse(o => { const q = gp(o); if (!o.isMesh || o.geometry.type !== 'BoxGeometry' || !o.material.transparent) return; const s = near(q.width, .74, .001) && near(q.depth, .453, .002) ? (near(q.height, .625, .002) ? 1.42 : 1.27) : near(q.width, .76, .001) && near(q.height, .675, .002) ? 1.46 : 0; if (s) { const lo = o.position.y - q.height / 2; o.scale.y = s / q.height; o.position.y = lo + s / 2; } });
  // 현관 앞 모래주머니: 방 안 모래주머니와 같은 모양
  B3D.job.old.then(ok => { const S = B3D.sets.old, m = ok && S && S.all.find(o => o.userData.tag === '#war' && o.userData.cls === 'cloth' && o.userData.room === '2E'); if (!m) return; const L = [];
    for (const [x, z, f] of [[-4.05, 10.25, 0], [4.05, 10.25, 1]]) S.all.filter(o => o.userData.tag === '#war' && o.userData.room === '2E' && /^(cloth|plain)$/.test(o.userData.cls)).forEach(o => { const a = o.geometry.attributes.position, ix = o.geometry.index.array, I = []; for (let i = 0; i < ix.length; i += 3) if (a.getY(ix[i]) < 4.75 && a.getZ(ix[i]) < -4.9 && a.getX(ix[i]) > 7) I.push(ix[i], ix[i + 1], ix[i + 2]); if (!I.length) return; const g = new THREE.BufferGeometry(); Object.keys(o.geometry.attributes).forEach(k => g.setAttribute(k, o.geometry.attributes[k])); g.setIndex(I); const q = new THREE.Mesh(g, o.material); q.position.set(x - (f ? -1 : 1) * 8.55, -4, z + (f ? -5.42 : 5.42)); if (f) q.rotation.y = Math.PI; g.computeBoundingSphere(); q.raycast = () => {}; q.castShadow = true; q.userData.batch = true; scene.add(q); L.push(q); });
    if (L.length) { regEra(L, WAR); setEra(curEra); } });
  // 지금 정문: 새 벽돌 기둥이 서면 옛 담 기둥은 치워요
  regEra(scene.children.filter(o => o.isMesh && near(o.position.z, 22, .01) && near(Math.abs(o.position.x), 1.8, .01) && (near(gp(o).width, .6, .001) || near(gp(o).width, .72, .001))), OLD);
  // 뒤뜰 길: 뒷문에서 방공호 출구까지, 입구까지 이어서
  { const front = scene.children.find(o => o.isMesh && o.geometry.type === 'PlaneGeometry' && near(gp(o).width, 3.2) && near(gp(o).height, 12)), P = scene.children.filter(o => o.isMesh && o.geometry.type === 'PlaneGeometry' && near(gp(o).width, 1.6) && near(gp(o).height, 6) && near(o.position.z, TZ + 3.2));
    if (front && P.length) { const u = front.geometry.attributes.uv; let mu = 0, mv = 0; for (let i = 0; i < u.count; i++) { mu = Math.max(mu, u.getX(i)); mv = Math.max(mv, u.getY(i)); } const slab = (w, d, x, z, turn) => { const g = new THREE.PlaneGeometry(w, d), a = g.attributes.uv; for (let i = 0; i < a.count; i++) { const s = a.getX(i) * w, t = a.getY(i) * d; a.setXY(i, (turn ? t : s) * mu / 3.2, (turn ? s : t) * mv / 12); } const m = new THREE.Mesh(g, front.material); m.rotation.x = -Math.PI / 2; m.position.set(x, .011, z); m.receiveShadow = true; m.raycast = () => {}; scene.add(m); return m; };
      P.forEach(o => { o.visible = false; ERA_REG.forEach(e => { const i = e.objs.indexOf(o); if (i >= 0) e.objs.splice(i, 1); }); }); regEra([slab(1.7, -TZ - 6.95, 0, (TZ - 6.55) / 2 - .0, 0), slab(1.7, 6, -9.6, TZ + 3.2, 0), slab(7.9, 1.7, -4.8, TZ + 5.35, 1)], NOW); } }
  // 지금 방공호: 새 등(받침 · 철망)과 벽을 따라 늘인 전선이 들어오면 원래 전구와 허공을 가르던 선은 치워요
  scene.children.forEach(o => { if (!o.isMesh || o.position.z > TZ) return; const q = gp(o), c = hex(o); if (c === 0xffb35a && near(q.radius, .06, .001) || c === 0x2a2420 && (near(q.height, .04, .001) && near(q.depth, .12, .001) || near(q.height, .012, .001) && q.width > 5)) B3D.hide(o, NOW, 'cave'); });
  // 탈출구 팻말을 새 나무 문에 붙이기
  exitDoor.children.forEach(o => { if (o.isMesh && o.geometry.type === 'PlaneGeometry') o.position.z -= .031; });
  // 안내판을 가리던 덤불
  { const b = new THREE.Box3(), c = new THREE.Vector3(); scene.children.forEach(o => { if (!o.isMesh || gp(o).width || !o.geometry.attributes.position || o.isInstancedMesh || o.position.z > -15 && o.position.lengthSq() > 0) return; b.setFromObject(o); b.getCenter(c); if (near(c.x, 3.72, .25) && near(c.z, -20.66, .25) && b.max.y < 1.6) regEra(o, OLD); }); }
  setEra(curEra);
}

/* ---------- 7. 옛 거울 · 서고 · 방공호 입구 ---------- */
// 옛 거울: 방 묶음에 함께 구워 두었어요. 서랍만 원래 서랍을 따라 움직여요
{
  const mg = window.MIRROR && MIRROR.mg, dr = mg && mg.children.find(o => o.isGroup);
  if (dr) { B3D.hide(mg, ['y1919', 'y1944', 'present']); let z = -1, n = 0; POST.push(() => { const S = [B3D.sets.now, B3D.sets.old].filter(Boolean); if (dr.position.z === z && S.length === n) return; z = dr.position.z; n = S.length; S.forEach(s => s.all.forEach(o => { if (o.userData.tag === '#mdr') { o.matrix.makeTranslation(0, 0, z); o.matrixWorldNeedsUpdate = true; } })); }); }
}
// 거울에 방 안이 비칠 때 쓰는 그래픽 프로그램도 미리 준비해 둬요
B3D.job.now.then(() => { const m = B3D.mirrors.find(x => x.set === 'now'); if (!m) return; const n = m.mt.clone(); n.envMap = new THREE.WebGLCubeRenderTarget(4).texture; n.combine = THREE.MultiplyOperation; n.reflectivity = 1; WARM.add([{ material: n, geometry: m.o.geometry }], false); });
{
  const PAST = ['y1944'], NOW = ['present'], BOTH = ['y1944', 'present'], near = (a, b, e = .012) => Math.abs(a - b) < e, hex = o => o.material && o.material.color ? o.material.color.getHex() : -1, gp = o => o.geometry && o.geometry.parameters || {};
  const pv = doors.seogo && doors.seogo.pivot, sq = pv && pv.parent, tg = interactables.torch && interactables.torch.obj, XN = cellX(1), keep = new Set(); let note = null, plate = null;
  // 서고: 이름판과 쪽지 글씨만 남기고 새 모형으로
  if (sq) sq.traverse(o => { if (!o.isMesh) return; const p = o.position; if (o.geometry.type === 'PlaneGeometry' && o.parent === sq && (near(p.y, 1.6) && near(p.x, 1.75) || near(p.y, .815, .004))) { keep.add(o); if (near(p.y, .815, .004)) note = o; else plate = o; return; } B3D.hide(o, BOTH, 'store'); });
  // 방공호 입구: 돌 틀 · 창살 · 자물쇠 상자 · 민트색 아치 · 출구 문짝
  let rail = null, box = null, leafX = 0; scene.children.forEach(o => { if (!o.isMesh) return; const p = o.position, q = gp(o); if (o.material === M.stone && near(p.z, TZ + .1) && (near(q.width, .5) && near(q.height, 3) || near(q.width, 3.4))) B3D.hide(o, BOTH, 'store'); else if (hex(o) === 0x9fbfb0 && near(p.z, TZ + .45, .02) || hex(o) === 0x14100c && near(q.radius, 1.2)) B3D.hide(o, NOW, 'store'); });
  scene.children.forEach(o => { if (o.isGroup && near(o.position.z, TZ + .75) && near(Math.abs(o.rotation.y), 1.2)) o.rotation.y = -Math.sign(o.rotation.y) * .3; });   // 벽 속에 묻혀 있던 창살 문짝을 바깥으로 젖혀 둬요
  gate.children.forEach(o => { const q = gp(o); if (near(q.width, .3) && near(q.height, .35)) { box = o; B3D.hide({ traverse: f => { f(o); o.children.forEach(c => { if (c.isGroup && c !== (GKEY && GKEY.key)) c.traverse(f); }); } }, BOTH, 'store'); } else { if (near(q.width, 2.4) && near(o.position.y, 2.3)) rail = o; if (o.isMesh) B3D.hide(o, BOTH, 'store'); } });
  exitDoor.children.forEach(o => { if (o.isMesh && near(gp(o).width, 1.8) && near(gp(o).height, 2.3)) { leafX = o.position.x; B3D.hide(o, ['y1944', 'present'], 'store'); } });
  B3D.job.store = Promise.all([B3D.addLit('store', 'store.rbm'), B3D.tex('b3_wood').ready]).then(([S]) => { B3D.applyCover();
    const T = t => S.byTag[t] || [], put = (t, to, x = 0, y = 0, z = 0) => T(t).forEach(o => { if (to) { S.g.remove(o); to.add(o); } o.position.set(x, y, z); o.updateMatrix(); o.receiveShadow = true; });
    const V = { vertexColors: true }, inner = { plain: B3D.basic(V), lwood: B3D.basic({ map: B3D.tex('b3_wood'), ...V }), bulb: B3D.basic(V), bulbin: B3D.basic(V) }; T('si').forEach(o => { o.material = inner[o.userData.cls] || inner.plain; });
    T('st').forEach(o => { o.material = inner[o.userData.cls] || inner.plain; }); if (plate) { plate.position.z += .05; const q = plate.geometry.parameters, b = new THREE.Mesh(new THREE.BoxGeometry(q.width + .06, q.height + .06, .3), new THREE.MeshLambertMaterial({ color: 0x2b211a })); b.position.z = -.153; b.raycast = () => {}; b.userData.batch = true; b.layers.mask = plate.layers.mask; plate.add(b); } if (note) note.material = B3D.basic({ map: note.material.map, color: 0xe2cfa4 }); WARM.add(T('si').concat(T('st')));
    if (sq) { put('so', null, sq.position.x, 0, sq.position.z); put('si', null, sq.position.x, 0, sq.position.z); T('so').forEach(o => { o.castShadow = true; }); put('sd', pv); if (tg) put('st', tg); sq.children.forEach(o => { if (o.isPointLight) o.visible = false; }); }
    else ['so', 'si', 'sd', 'st'].forEach(t => T(t).forEach(o => S.g.remove(o)));
    if (rail) put('gg', gate, rail.position.x, 0, rail.position.z); if (box) put('gl', gate, box.position.x, box.position.y, box.position.z); put('gx', exitDoor, leafX);
    // 자리를 옮겨 단 조각은 시대와 문 열림에 맞춰 켜고 꺼요
    let k = ''; POST.push(() => { const now = curEra === 'present', c = camera.position, deep = c.z < TZ - 1.5 && c.y < 4, open = pv && pv.rotation.y > .02 && c.z < 2, key = curEra + deep + state.dark + open + gateOpen; if (key === k) return; k = key; LAYV.v++; const past = curEra === 'y1919'; S.g.visible = !past;
      const on = { so: !deep && !state.dark, si: !deep && !state.dark && open, sd: !past && !deep, st: !past && !now, gc: true, gn: now, gf: !deep, gm: now && !deep, gg: !past && !now, gl: !past && !now, gx: !past && !now }; S.all.forEach(o => { o.visible = !!on[o.userData.tag]; }); });
  }).catch(e => { console.warn('서고 새 모형을 불러오지 못했어요', e && e.message); B3D.dropSet('store'); });
  // 벽 글자: 떠 있던 판은 누르기 판정용으로만 두고, 바위 면에 바로 새긴 글자를 보여 줘요
  const carve = ch => { const c = document.createElement('canvas'); c.width = c.height = 256; const g = c.getContext('2d'), R = rng(ch.charCodeAt(0)); g.textAlign = 'center'; g.textBaseline = 'middle'; g.font = '700 196px "Gowun Batang", "Nanum Myeongjo", serif'; const put = (x, y, f) => { g.fillStyle = f; g.fillText(ch, 128 + x, 136 + y); };
    g.shadowColor = 'rgba(12,8,5,.75)'; g.shadowBlur = 9; put(0, 0, 'rgba(24,17,11,.9)'); g.shadowBlur = 0; put(3.5, 4, 'rgba(255,238,204,.62)'); put(-3.5, -4, 'rgba(14,9,6,.95)'); put(0, 0, '#dcc79c');
    g.globalCompositeOperation = 'source-atop'; for (let i = 0; i < 520; i++) { g.fillStyle = R() < .55 ? `rgba(70,54,36,${R() * .34})` : `rgba(255,246,220,${R() * .3})`; g.save(); g.translate(R() * 256, R() * 256); g.rotate(-.9 + R() * .5); g.fillRect(0, 0, 3 + R() * 13, 1 + R() * 1.8); g.restore(); }
    g.globalCompositeOperation = 'destination-out'; for (let i = 0; i < 150; i++) { g.fillStyle = `rgba(0,0,0,${.2 + R() * .5})`; g.beginPath(); g.arc(R() * 256, R() * 256, .6 + R() * 2.1, 0, 7); g.fill(); } g.globalCompositeOperation = 'source-over'; return c; };
  const word = Array.isArray(CONFIG.tunnelWord) ? CONFIG.tunnelWord : [...CONFIG.tunnelWord]; const cut = () => { letterMeshes.forEach((m, i) => { const t = new THREE.CanvasTexture(carve(word[i])), o = m.material; t.anisotropy = 4; t.encoding = o.map ? o.map.encoding : t.encoding; const n = new THREE.MeshPhongMaterial({ map: t, transparent: true, depthWrite: false, shininess: 6, specular: 0x14100c, polygonOffset: true, polygonOffsetFactor: 0, polygonOffsetUnits: -3, color: 0xb3a68e }); n.emissive.copy(o.emissive || new THREE.Color(0x120d08)); m.material = n; if (!m.userData.cut) { m.userData.cut = 1; B3D.hide(m, ['y1919', 'y1944'], 'cave'); const q = new THREE.Mesh(m.geometry, n); q.raycast = () => {}; q.position.z = -.055; q.layers.mask = m.layers.mask & (1 | 1 << 30) ? 1 : m.layers.mask; m.add(q); } }); B3D.applyCover(); LAYV.v++; };
  // 글꼴이 들어온 뒤에, 굴 모형이 있을 때만(없으면 원래 판 그대로)
  B3D.job.cave.then(() => { if (!B3D.sets.cave) return; const go = () => setTimeout(cut, 0); try { document.fonts.load('700 40px "Gowun Batang"', word.join('')).then(go, go); } catch (e) { go(); } });
  // 손전등: 가운데가 하얗게 타지 않고 가장자리가 부드럽게 번지게
  flash.penumbra = 1; flash.angle = .62;
}

/* ---------- 8. 가볍게 그리기 ---------- */
// 조명: 장면에 등불이 몇 개든 그래픽 쪽에는 늘 같은 수(가까운 6개)만 보내요. 시대가 바뀌어도 그래픽 프로그램을 새로 만들지 않아 멈칫하지 않아요
const LAMP6 = (() => {
  const all = [], pool = [], a = new THREE.Vector3(), c = new THREE.Vector3(); scene.traverse(o => { if (o.isPointLight) all.push(o); }); all.forEach(o => { let on = o.visible; Object.defineProperty(o, 'visible', { get: () => false, set: v => { on = v; } }); Object.defineProperty(o, 'lit', { get: () => on }); });   // 게임 코드가 켜고 끄는 값은 따로 기억해요
  for (let i = 0; i < 6; i++) { const l = new THREE.PointLight(0xffffff, 0, 1, 1); scene.add(l); pool.push(l); }
  const lit = l => { if (!l.lit || !(l.intensity > 0) || !(l.layers.mask & 1)) return false; for (let p = l.parent; p; p = p.parent) if (!p.visible) return false; return true; };
  const set = () => { camera.getWorldPosition(c); const on = all.filter(lit); if (on.length > 6) { on.forEach(l => { l._d = a.setFromMatrixPosition(l.matrixWorld).distanceTo(c) - (l.distance || 9); }); on.sort((p, q) => p._d - q._d); }
    for (let i = 0; i < 6; i++) { const p = pool[i], l = on[i]; if (!l) { p.intensity = 0; continue; } l.updateWorldMatrix(true, false); p.position.setFromMatrixPosition(l.matrixWorld); p.color.copy(l.color); p.intensity = l.intensity; p.distance = l.distance; p.decay = l.decay; } };
  return { all, pool, set };
})();
// 미리 준비: 그래픽 프로그램 만들기와 그림 올리기를 잘게 나눠, 화면이 쉬는 틈(시작 화면 · 이야기 창)에 해 둬요
const WARM = (() => {
  const done = new WeakSet(), sent = new WeakSet(), q = [], tq = [], one = [], lights = []; scene.traverse(o => { if (o.isLight && !(o.isPointLight && !LAMP6.pool.includes(o))) lights.push(o); });
  const world = { isScene: true, fog: scene.fog, environment: null, traverseVisible: f => lights.forEach(f), traverse: f => one.forEach(f) }, list = m => Array.isArray(m) ? m : [m];
  const maps = o => list(o.material).forEach(m => { if (m) ['map', 'lightMap', 'bumpMap', 'normalMap', 'matcap'].forEach(k => { const t = m[k]; if (t && !sent.has(t)) { sent.add(t); tq.push(t); } }); });
  const make = o => { const ms = list(o.material).filter(m => m && !done.has(m)); if (!ms.length) return false; ms.forEach(m => done.add(m)); one[0] = o; try { renderer.compile(world, camera); } catch (e) {} return true; };
  const send = t => { const im = t.image; if (!im || !t.version || t.paint || !(im.naturalWidth || im.getContext && im.width > 1)) return false; try { renderer.initTexture(t); } catch (e) {} return true; };
  const calm = () => state.mode !== 'play' || !!state.modal;
  const run = ms => { const t = performance.now(); let n = 0; while (performance.now() - t < ms) { if (q.length) { if (make(q.shift())) n++; } else if (tq.length) { if (send(tq.shift())) n++; } else break; } return n; };
  POST.push(() => { if ((q.length || tq.length) && calm()) run(5); });
  return { left: () => [q.length, tq.length], add: (objs, pics = true) => { objs.forEach(o => { if (!o || !o.material) return; if (list(o.material).some(m => m && !done.has(m))) q.push({ material: o.material, geometry: o.geometry, isInstancedMesh: o.isInstancedMesh, instanceColor: o.instanceColor || null, receiveShadow: !!o.receiveShadow }); if (pics) maps(o); }); },   // 재질이 나중에 바뀌어도 지금 재질로 준비해요
    // 첫 화면에 보이는 것만 먼저. 여는 화면의 벽돌이 멈추지 않게 조금씩
    first: async tell => { const ca = [camera.position.clone(), camera.quaternion.clone()]; camera.position.set(0, 9, 30); camera.lookAt(0, 4.5, 0); camera.updateMatrixWorld(true); scene.updateMatrixWorld(true); setEra(curEra); LAMP6.set(); VIEW.scan(); VIEW.set();
      const fr = new THREE.Frustum().setFromProjectionMatrix(new THREE.Matrix4().multiplyMatrices(camera.projectionMatrix, camera.matrixWorldInverse)), L = []; const see = o => { if (!o.visible) return; if ((o.isMesh || o.isSprite || o.isLine || o.isPoints) && o.material && o.layers.test(camera.layers) && VIEW.sees(VIEW.zone(o)) && (o.isSprite || !o.frustumCulled || !o.geometry || fr.intersectsObject(o))) L.push(o); o.children.forEach(see); }; see(scene);
      const T = new Set(); L.forEach(o => list(o.material).forEach(m => { if (m) ['map', 'lightMap', 'bumpMap', 'normalMap'].forEach(k => m[k] && T.add(m[k])); })); const all = L.length + T.size; let k = 0, t = performance.now(); const tick = async () => { k++; if (performance.now() - t > 14) { tell(k / all); await new Promise(r => requestAnimationFrame(r)); t = performance.now(); } };
      for (const o of L) { make(o); await tick(); } for (const x of T) { if (!sent.has(x)) { sent.add(x); send(x); } await tick(); } camera.position.copy(ca[0]); camera.quaternion.copy(ca[1]); tell(1); } };
})();
// 보이지 않는 곳 건너뛰기: 밖에 있으면 방 안 물건을, 방에 있으면 다른 층과 굴 속을 그리지 않아요(누르기 · 충돌 · 이야기는 그대로)
const VIEW = (() => {
  const bb = new THREE.Box3(), c = new THREE.Vector3(), zones = new WeakMap(), P = { loose: [], cut: [], key: '' }, S = { in: false, tun: false, all: true, lv: 1, hall: false, side: 'H', peek: '' };
  const at = b => { b.getCenter(c); if (b.max.z < TZ - .2 && b.max.y < 4.4) return 'T'; if (b.min.x < -10.05 || b.max.x > 10.05 || b.min.z < -5.99 || b.max.z > (b.min.x > -3.05 && b.max.x < 3.05 ? 7.42 : 5.99) || b.min.y < -.3 || b.max.y > 8.06) return '';
    const lv = c.y > 3.9 ? '2' : '1', r = x => x < -3.02 ? 'W' : x > 3.02 ? 'E' : 'H', p = r(b.min.x + .05), q = r(b.max.x - .05); if (b.min.y < 3.7 && b.max.y > 4.3) return p === 'H' && q === 'H' ? '0H' : ''; return lv + (p === q ? p : '*'); };
  const free = new Set(); const roam = o => o && o.traverse && o.traverse(k => free.add(k)); [typeof marker !== 'undefined' && marker, typeof boy !== 'undefined' && boy, typeof passing !== 'undefined' && passing, camera, skyDome].forEach(roam); FIGS.forEach(F => roam(F.g)); Object.values(doors).forEach(d => { roam(d.pivot); roam(d.g); });
  const zone = o => { if (free.has(o)) return ''; let z = zones.get(o); if (z !== undefined && !o._dyn) return z; if (o.isInstancedMesh || !o.isSprite && !o.geometry) z = ''; else { o.updateWorldMatrix(true, false); if (o.isSprite) { c.setFromMatrixPosition(o.matrixWorld); bb.min.copy(c).addScalar(-.3); bb.max.copy(c).addScalar(.3); if (o.scale.x > 3) bb.min.x -= 99; } else { if (!o.geometry.boundingBox) o.geometry.computeBoundingBox(); bb.copy(o.geometry.boundingBox).applyMatrix4(o.matrixWorld); } z = bb.isEmpty() ? '' : at(bb); } zones.set(o, z); return z; };
  const sees = z => { if (!z) return true; if (S.all) return true; if (z === 'T') return S.tun; if (S.in) return z[0] === '0' || +z[0] === S.lv || S.hall && (z[1] === 'H' || z[1] === '*') || S.peek !== '' && z[0] === S.peek[0] && (z[1] === S.peek[1] || z[1] === '*'); return S.open && (z[1] === 'H' || z[1] === '*' || z[0] === '1' && S.side.includes(z[1])); };
  const point = p => { bb.min.copy(p).addScalar(-.3); bb.max.copy(p).addScalar(.3); return at(bb); };
  const recut = () => { P.cut = P.loose.filter(x => !sees(x.z)).map(x => x.o); };
  const scan = () => { P.loose = []; const walk = o => { if (o.name && o.name.startsWith('b3d-') || free.has(o)) return; if ((o.isMesh || o.isSprite || o.isLine || o.isPoints) && o._hm === undefined && !o.userData.zoned) { const z = zone(o); if (z) P.loose.push({ o, z }); } o.children.forEach(walk); }; scene.children.forEach(walk); recut(); };
  const set = () => { const p = camera.position, inb = Math.abs(p.x) < 10.1 && p.z > -6.1 && p.z < 7.6 && p.y > -.5 && p.y < 8.1 && !state.dark; S.in = inb; S.lv = p.y > 4.1 ? 2 : 1; S.hall = Math.abs(p.x) < 3.2; S.peek = inb && B3D.peek ? B3D.peek() : ''; S.all = !B3D.extOn || state.mode === 'cameo' || state.mode === 'ret'; const front = p.z > 0, d = front ? p.z - 7.5 : -6 - p.z, m = front ? .235 : .286; S.open = (front ? doors.front.cur : doors.back.cur) > .02;
    S.side = 'H' + (1 + p.x > m * d ? 'W' : '') + (1 - p.x > m * d ? 'E' : ''); S.tun = state.dark || !inb && (p.z < -5.8 || Math.abs(p.x) > 9.9) || inb && S.hall && doors.back.cur > .02; const k = [S.in, S.lv, S.hall, S.all, S.open, S.side, S.tun, S.peek].join(); if (k !== P.key) { P.key = k; recut(); return true; } return false; };
  let next = 0; POST.push(() => { set(); const t = performance.now(); if (t > next) { next = t + 4000; if (!P.n || state.mode !== 'play' || state.modal) { P.n = 1; scan(); } } });
  // 그리는 동안에만 잠깐 감췄다가 되돌려요
  const _r = renderer.render; renderer.render = function (s, cam) { if (s !== scene) return _r.apply(this, arguments); const hid = []; if (cam === camera) { scene.updateMatrixWorld(); LAMP6.set(); CROWD.draw(); scene.autoUpdate = false; } const all = scene.children, live = LIVE.get(), had = live.length; for (const o of P.cut) if (o.visible) { o.visible = false; hid.push(o); } scene.children = live; try { return _r.apply(this, arguments); } finally { scene.children = all; if (live.length > had) all.push(...live.splice(had)); scene.autoUpdate = true; for (const o of hid) o.visible = true; } };
  return { S, P, zone, sees, scan, set, point };
})();
// 여러 조각으로 된 문짝 · 배 · 수레를 한 덩어리로: 조각은 누르기 판정용으로 남기고, 화면에는 합친 것을 그려요
const KNIT = (() => {
  const HID = 1 << 30, made = [];
  // root 를 따라 함께 움직이는 조각만 합쳐요(stop 에 적힌 것은 따로 움직이므로 그 앞에서 멈춰요)
  const knit = (root, stop = [], door = null) => { const by = new Map(), S = new Set(stop); const walk = o => { if (o !== root && (S.has(o) || !o.visible)) return; const m = o.material; if (o.isMesh && !o.isInstancedMesh && !Array.isArray(m) && (m.isMeshLambertMaterial || m.isMeshPhongMaterial) && !m.transparent && !m.vertexColors && !o.userData.batch && o.geometry.attributes.normal && o._hm === undefined) { const k = [m.type, m.map ? m.map.uuid : '', m.specular ? m.specular.getHex() + '/' + m.shininess : '', m.emissive ? m.emissive.getHex() : '', m.side, m.bumpMap ? m.bumpMap.uuid : ''].join(); (by.get(k) || by.set(k, []).get(k)).push(o); } o.children.forEach(walk); }; walk(root);
    by.forEach(L => { if (L.length < 2) return; const mt = L[0].material.clone(); mt.color.setRGB(1, 1, 1); mt.vertexColors = true; const q = new THREE.Mesh(fuseGeo(L, root, !!mt.map), mt); q.raycast = () => {}; q.userData.batch = true; q.castShadow = L.some(o => o.castShadow); q.receiveShadow = L.some(o => o.receiveShadow); root.add(q); L.forEach(o => { o.userData.batch = true; }); made.push({ q, L, door }); }); };
  const hide = () => { LAYV.v++; made.forEach(({ q, L }) => { const m = L[0].layers.mask; q.layers.mask = m & HID ? m & ~HID | 1 : m; L.forEach(o => { if (o.layers.mask & 1) o.layers.mask = o.layers.mask & ~1 | HID; }); }); };
  const _se = setEra; setEra = function () { made.forEach(({ L }) => L.forEach(o => { if (o.layers.mask & HID) o.layers.mask = o.layers.mask & ~HID | 1; })); const r = _se.apply(this, arguments); hide(); return r; };
  const f = doors.front.pivot, right = f.children.find(o => o.isGroup && o.children.some(k => k.isGroup)); const at = x => new THREE.Matrix4().makeTranslation(x, 0, 7.5); if (right) knit(right, [], at(1)); knit(f, right ? [right] : [], at(-1));
  STEAMERS.forEach(g => knit(g, g.children.filter(o => o.userData.wave)));
  scene.children.filter(o => o.isGroup && !STEAMERS.includes(o) && Math.abs(o.position.y - SEA_Y) < 1 && o.position.z > 60 && o.children.length > 3 && o.children.every(k => k.isMesh)).forEach(g => knit(g));
  STREET.forEach(s => { const u = s.g.userData, own = s.g.children.filter(o => o.userData.legs || o.children.some(k => k.userData && k.userData.legs)); if (s.kind === 'rick') knit(s.g, own); if (s.kind === 'bike') { const w = u.wheels.concat(u.crank); w.forEach(o => knit(o)); knit(s.g, own.concat(w)); } });
  hide(); return { knit, made, hide };
})();
// 자리 셈 줄이기: 움직이지 않은 물체의 자리는 다시 셈하지 않아요. 물체 7천여 개를 한 줄로 늘어놓고, 바뀐 것과 그 아래 딸린 것만 새로 셈해요
const FLAT = (() => {
  let ver = 0, built = -1, n = 0, O = [], P = [], Q = [], S = [], up = null, auto = null, cam = null, hot = null, C = null; const proto = THREE.Object3D.prototype, full = proto.updateMatrixWorld;
  for (const k of ['add', 'remove', 'attach', 'clear']) { const f = proto[k]; if (f) proto[k] = function () { ver++; return f.apply(this, arguments); }; }
  const build = () => { built = ver; const old = new Map(); for (let i = 0; i < n; i++) old.set(O[i], i); const C0 = C; O = []; const U = []; const walk = (o, p) => { const i = O.push(o) - 1; U.push(p); for (const c of o.children) walk(c, i); }; walk(scene, -1); n = O.length; P = O.map(o => o.position); Q = O.map(o => o.quaternion); S = O.map(o => o.scale); up = Int32Array.from(U); auto = Uint8Array.from(O, o => o.matrixAutoUpdate ? 1 : 0); cam = Uint8Array.from(O, o => o.isCamera ? 1 : 0); hot = new Uint8Array(n); C = new Float64Array(n * 10).fill(NaN);
    for (let i = 0; i < n; i++) { const j = old.get(O[i]); if (j !== undefined && O[i]._up === O[i].parent) for (let k = 0; k < 10; k++) C[i * 10 + k] = C0[j * 10 + k]; else O[i].matrixWorldNeedsUpdate = true; O[i]._up = O[i].parent; } };
  const run = force => { if (ver !== built) build(); if (force) hot.fill(1);
    for (let i = 0; i < n; i++) { const p = P[i], q = Q[i], s = S[i], k = i * 10; let h = force || i && hot[up[i]] ? 1 : 0, o = null;
      if (auto[i]) { if (C[k] !== p.x || C[k + 1] !== p.y || C[k + 2] !== p.z || C[k + 3] !== q._x || C[k + 4] !== q._y || C[k + 5] !== q._z || C[k + 6] !== q._w || C[k + 7] !== s.x || C[k + 8] !== s.y || C[k + 9] !== s.z) { C[k] = p.x; C[k + 1] = p.y; C[k + 2] = p.z; C[k + 3] = q._x; C[k + 4] = q._y; C[k + 5] = q._z; C[k + 6] = q._w; C[k + 7] = s.x; C[k + 8] = s.y; C[k + 9] = s.z; o = O[i]; o.updateMatrix(); h = 1; } }
      else if (O[i].matrixWorldNeedsUpdate) h = 1;
      hot[i] = h; if (h) { o = o || O[i]; if (i) o.matrixWorld.multiplyMatrices(O[up[i]].matrixWorld, o.matrix); else o.matrixWorld.copy(o.matrix); o.matrixWorldNeedsUpdate = false; if (cam[i]) o.matrixWorldInverse.copy(o.matrixWorld).invert(); } } };
  scene.updateMatrixWorld = run; return { run, stat: () => [n, ver] };
})();
// 그릴 것이 하나도 없는 덩어리(다른 시대 물체, 묶음으로 합쳐진 조각)는 그리는 동안 목록에서 빼요
const LIVE = (() => {
  let seen = -1, len = -1, list = [], t0 = 0; const any = o => { if ((o.isMesh || o.isSprite || o.isLine || o.isPoints || o.isLight) && o.layers.mask & 1) return true; for (const c of o.children) if (any(c)) return true; return false; };
  return { get: () => { const t = performance.now(); if (LAYV.v !== seen || scene.children.length !== len || t - t0 > 1500) { seen = LAYV.v; len = scene.children.length; t0 = t; list = scene.children.filter(o => o.isLight || o.isCamera || any(o)); } return list; }, n: () => list.length };
})();
// 굴 천장의 전구 빛무리 91개를 점 하나하나가 아니라 한 묶음으로
{
  const by = new Map(); scene.children.forEach(o => { if (o.isSprite && o.position.z < TZ && o.position.y < TH && o.scale.x === o.scale.y) { const k = o.material.uuid + o.scale.x; (by.get(k) || by.set(k, []).get(k)).push(o); } });
  by.forEach(L => { if (L.length < 6) return; const m = L[0].material, g = new THREE.BufferGeometry().setFromPoints(L.map(o => o.position)), s = L[0].scale.x, p = new THREE.Points(g, new THREE.PointsMaterial({ map: m.map, color: m.color, opacity: m.opacity, transparent: true, depthWrite: false, fog: m.fog, toneMapped: m.toneMapped, blending: m.blending, sizeAttenuation: true, size: s })); p.raycast = () => {}; p.layers.mask = L[0].layers.mask; scene.add(p);
    const r = ERA_REG.find(e => e.objs.includes(L[0])); L.forEach(o => { scene.remove(o); ERA_REG.forEach(e => { const i = e.objs.indexOf(o); if (i >= 0) e.objs.splice(i, 1); }); }); if (r) r.objs.push(p); POST.push(() => { p.material.size = s / Math.tan(camera.fov * Math.PI / 360); }); });
}

// 2층 가운데 진열장의 1관 모형: 바깥 모형을 21.5분의 1로 줄여 그대로 놓아요(같은 건물이 두 모습으로 보이지 않게)
B3D.job.kwan = Promise.all([B3D.job.ext, B3D.job.now]).then(() => {
  const S = B3D.sets.now, E = scene.children.find(o => o.name === 'b3d-ext'); if (!S || !E) return; const gone = S.all.filter(o => o.userData.tag === '#kwan'); gone.forEach(o => S.g.remove(o)); S.all = S.all.filter(o => !gone.includes(o));
  const k = 1 / 21.5, M = new THREE.Matrix4().makeTranslation(.65, 4.302, 5.02).multiply(new THREE.Matrix4().makeRotationY(Math.PI)).multiply(new THREE.Matrix4().makeScale(k, k, k)), put = (g, m, at) => { const o = new THREE.Mesh(g, m); o.matrixAutoUpdate = false; o.matrix.copy(M); if (at) o.matrix.multiply(at); o.raycast = () => {}; Object.assign(o.userData, { batch: true, room: '2H', cls: 'kwan', tag: '#kwan' }); S.g.add(o); S.all.push(o); };
  E.children.forEach(o => { const a = o.geometry.attributes, p = a.position, ix = o.geometry.index.array, I = []; for (let i = 0; i < ix.length; i += 3) if (p.getX(ix[i]) < 10.75 && p.getX(ix[i + 1]) < 10.75 && p.getX(ix[i + 2]) < 10.75) I.push(ix[i], ix[i + 1], ix[i + 2]);
    const g = new THREE.BufferGeometry(); for (const n of ['position', 'uv', 'uv2']) if (a[n]) g.setAttribute(n, a[n]); if (o.userData.c1) g.setAttribute('color', o.userData.c1); g.setIndex(I); g.computeBoundingSphere(); const m = o.material.clone(), c = (o.material.userData.k || 1) * .96; m.color.setRGB(c, c, c); if (/brick/.test(o.userData.cls)) m.color.multiply(new THREE.Color(.95, .9, .88)); if (m.lightMap) m.lightMap = B3D.extLight.now; if (o.userData.cls === 'glassx') m.map = B3D.tex('b3_glass_out', false); m.fog = false; put(g, m); });
  KNIT.made.filter(x => x.door).forEach(x => put(x.q.geometry, x.q.material, x.door)); B3D.refresh();
}).catch(e => console.warn('1관 모형', e && e.message));
// 진열장 옆 흰 안내대에 이름을 적어요
{ const t = textPlane([{ t: '1관 건물 모형', size: .032, bold: true }, { t: '지붕틀 모형', size: .032, bold: true }], .2, .13, { bg: '#eeeae2', fg: '#2a211a', border: false }); t.position.set(-1.55, 4.92, 4.655); t.rotation.y = Math.PI; scene.add(t); regEra(t, ['present']); setEra(curEra); }

/* ---------- 끝: 첫 화면에 필요한 것 · 모두 끝난 때 ---------- */
B3D.first = Promise.all(['ext', 'yard', 'grass'].map(k => B3D.job[k])).then(() => { B3D.opened = true; });
B3D.whole = Promise.all(Object.values(B3D.job)).then(() => { B3D.full = true; });
OPENED.then(() => { const all = []; scene.traverse(o => { if (o.material) all.push(o); }); all.sort((a, b) => (b.layers.mask & 1) - (a.layers.mask & 1)); WARM.add(all, false); });
// 시작 영상에 나오는 1층 서쪽 전시실의 그림판을 미리 그려 둬요
OPENED.then(() => NET.stage(1)).then(() => mxPaintSoon(w => w.y < 3.9 && w.x < -3 && Math.abs(w.z) < 6.3));
// 1944년 바닥 · 벽 무늬도 미리 받아 둬요
OPENED.then(() => NET.stage(2)).then(() => ['b3_floor_war', 'b3_wall_war', 'b3_glass_war', 'b3_glass_night'].forEach(n => B3D.tex(n, !/glass/.test(n))));
