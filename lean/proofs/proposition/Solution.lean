import Target
import CayleyMax

theorem wishpool_solution : wishpool_target_prop := by
  intro m p q he
  have hEq : Nat.card {w : CayleyMax.Word (m+1) // ¬ CayleyMax.Contains p w} =
      Nat.card {w : CayleyMax.Word (m+1) // ¬ CayleyMax.Contains q w} :=
    he (m+1)
  have hp := CayleyMax.hosts_and_avoiders p
  have hq := CayleyMax.hosts_and_avoiders q
  rcases lt_trichotomy p.1 q.1 with hl | heq | hg
  · have hs := CayleyMax.hosts_strict p q hl
    omega
  · exact heq
  · have hs := CayleyMax.hosts_strict q p hg
    omega
