import VRCertFullData
import VRCertRank
import Mathlib.Order.Fin.Basic

/-! A real rank-52 witness among increasing seven-tuples from eleven vertices. -/

namespace VR

namespace Cert.Full

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem increasing : ∀ i, StrictMono (family i) := by
  simp only [Fin.strictMono_iff_lt_succ]
  decide +kernel

private theorem packed : wellPacked 52 velocity = true := by decide +kernel
private theorem verified : every 52 rowCheck = true := by decide +kernel

theorem lower :
    52 ≤ (Matrix.of fun i => faceRow (realPoint point) (family i)).rank :=
  certified_rank point family id weights scales velocity 480
    (by decide) packed (by decide) (by decide) verified

end Cert.Full

theorem full_witness : ∃ (p : Fin 11 → Fin 8 → ℝ) (f : Fin 52 → Fin 7 → Fin 11),
    (∀ i, StrictMono (f i)) ∧ 52 ≤ (Matrix.of fun i => faceRow p (f i)).rank :=
  ⟨Cert.realPoint Cert.point, Cert.Full.family, Cert.Full.increasing, Cert.Full.lower⟩

end VR
