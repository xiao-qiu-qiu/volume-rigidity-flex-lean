# Apex-Metric Volume Flexes: Refuting CJT Conjecture 22 and LNPR Hall Conjectures 4.1–4.2 (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (5 pages)](paper/volume_rigidity_flex_paper.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional, **pure-Mathlib Lean 4.36.0** formalization and unified manuscript **refuting two published volume-rigidity conjectures** via a single normalized inverse apex-metric flex mechanism: (1) **Conjecture 22 of Cruickshank–Jackson–Tanigawa** (*Combinatorica* 46, 2026, `10.1007/s00493-026-00218-x`) fails in every dimension $d \ge 7$ with an explicit $(d-3)(d-6)/2$-dimensional smooth equal-volume noncongruent deformation (`VR.apex_metric_flex`, `VR.cjt_conjecture_22`); (2) **Conjectures 4.1 and 4.2 of Lew–Nevo–Peled–Raz** (*Forum Math. Sigma* 13:e195, 2025, `10.1017/fms.2025.10140`) fail for an explicit 11-vertex octahedral cone in $(k,d)=(6,8)$ whose ordinary rigidity rank and incidence matching both equal $52$ while its generic volume rigidity rank is exactly $47$ (`VR.lnpr_conjectures_4_1_and_4_2`). *(Does not refute the closed-manifold rigidity conjecture.)*

---

## Main Formalized Targets

- **3 verified native targets** (`VR`): `VR.apex_metric_flex`, `VR.cjt_conjecture_22`, `VR.lnpr_conjectures_4_1_and_4_2`.

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download the binary-free cross-platform kernel bundle `VolumeRigidityFlex-4.36.0-kernel.zip` (41.85 MB) from **GitHub Release (`v1.0.0`)**, unzip it, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA-256 091e6b45a4ea212b69c7eca8965a21ebdc02c77378529f5597217d3019e947b4` (`volume-rigidity-flex.jsonl`, 269,511,403 bytes, 30,493 theorem entries)
- Axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## Verification Summary & AI Contribution Statement

- **Proof corpus**: 34 pure-Mathlib Lean 4.36.0 modules, zero `sorry`, zero custom axioms.
- **AI Contribution Statement**: This work was conducted through human–AI collaboration. The mathematical proofs and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex) purely over Mathlib. **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, binary-free cross-platform verification-kit packaging, manuscript editing, bilingual documentation, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.
