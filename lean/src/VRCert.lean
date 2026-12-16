import VRCertData
import VRCertRank

/-!
One ternary configuration works for both ranks. On the selected rows
the two integer products are 2 I and 480 I before restoring the nonzero
Gram factors. All numerical checks reduce in the Lean kernel.
-/

namespace VR

namespace Cert

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem edge_packed : wellPacked 52 edgeVelocity = true := by decide +kernel
private theorem face_packed : wellPacked 47 faceVelocity = true := by decide +kernel

private theorem edge_verified : every 52 edgeCheck = true := by decide +kernel
private theorem face_verified : every 47 faceCheck = true := by decide +kernel

theorem edge_lower :
    52 ≤ (Matrix.of fun i => edgeRow (realPoint point) (edges i)).rank := by
  simp_rw [edge_is_face]
  exact certified_rank point edges id (fun _ _ _ => 1) edgeScale edgeVelocity 2
    (by decide) edge_packed (by decide) (by decide) edge_verified

theorem face_lower :
    47 ≤ (Matrix.of fun i => faceRow (realPoint point) (faces i)).rank :=
  certified_rank point faces selectFace weight faceScale faceVelocity 480
    (by decide) face_packed (by decide) (by decide) face_verified

end Cert

theorem rank_witness : ∃ p : Fin 11 → Fin 8 → ℝ,
    52 ≤ (Matrix.of fun i => edgeRow p (edges i)).rank ∧
    47 ≤ (Matrix.of fun i => faceRow p (faces i)).rank :=
  ⟨Cert.realPoint Cert.point, Cert.edge_lower, Cert.face_lower⟩

end VR
