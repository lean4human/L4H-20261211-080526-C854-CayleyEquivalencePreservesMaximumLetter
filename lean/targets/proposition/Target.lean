import Mathlib

def wishpool_target_prop : Prop :=
  let CayleyWord : ℕ → Type :=
    fun n => Σ k : ℕ, {w : Fin n → Fin k // Function.Surjective w}
  let avoiderCount (m n : ℕ) (p : CayleyWord m) : ℕ :=
    Nat.card {w : CayleyWord n //
      ¬ ∃ positions : Fin m → Fin n,
        StrictMono positions ∧
          ∀ i j : Fin m, i < j →
            ((w.2.1 (positions i) < w.2.1 (positions j) ↔ p.2.1 i < p.2.1 j) ∧
             (w.2.1 (positions i) = w.2.1 (positions j) ↔ p.2.1 i = p.2.1 j))}
  ∀ (m : ℕ) (p q : CayleyWord m),
    (∀ n : ℕ, avoiderCount m n p = avoiderCount m n q) → p.1 = q.1
