# Independent Verification Guide — Apex-Metric Volume Flexes: Refuting CJT Conjecture 22 and LNPR Hall Conjectures 4.1–4.2 (Lean 4)

## Fast-Track Offline Kernel Replay (Zero Mathlib / Lake Needed)

1. Install official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and **Python 3.10+**.
2. Download and unzip `VolumeRigidityFlex-4.36.0-kernel.zip` (41.85 MB, SHA-256 `dcc0d6c32cfba77e37499ce97fa1cf13a694a3045194f003143ecab0f286fe07`).
3. Run from the extracted root directory:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

### Expected Output (Exit Code `0`)
- `SHA-256 091e6b45a4ea212b69c7eca8965a21ebdc02c77378529f5597217d3019e947b4` (`volume-rigidity-flex.jsonl`, 269,511,403 bytes, 30,493 theorem entries)
- **3 verified native targets** (`VR`): `VR.apex_metric_flex`, `VR.cjt_conjecture_22`, `VR.lnpr_conjectures_4_1_and_4_2`.
- `Axioms Classical.choice, Quot.sound, propext` · `Lean default kernel accepts the solution` · `leanchecker exit 0`
