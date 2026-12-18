import Target

namespace CayleyMax

open Function

abbrev Word (n : ℕ) := Σ k : ℕ, {w : Fin n → Fin k // Surjective w}

def Contains {m n : ℕ} (p : Word m) (w : Word n) : Prop :=
  ∃ positions : Fin m → Fin n, StrictMono positions ∧
    ∀ i j : Fin m, i < j →
      ((w.2.1 (positions i) < w.2.1 (positions j) ↔ p.2.1 i < p.2.1 j) ∧
       (w.2.1 (positions i) = w.2.1 (positions j) ↔ p.2.1 i = p.2.1 j))

abbrev Hosts {m : ℕ} (p : Word m) := {w : Word (m+1) // Contains p w}

theorem rank_le {n : ℕ} (w : Word n) : w.1 ≤ n := by
  have h := Fintype.card_le_of_surjective w.2.1 w.2.2
  simpa using h

def wordEncoding {n : ℕ} (w : Word n) : Fin (n+1) × (Fin n → Fin (n+1)) :=
  (⟨w.1, by have := rank_le w; omega⟩,
   fun i => ⟨(w.2.1 i).val, by have := rank_le w; have := (w.2.1 i).isLt; omega⟩)

theorem wordEncoding_injective (n : ℕ) : Injective (@wordEncoding n) := by
  intro x y h
  rcases x with ⟨k, f, hf⟩
  rcases y with ⟨l, g, hg⟩
  have hk : k = l := congrArg (fun a => a.1.val) h
  subst l
  have hfg : f = g := by
    funext i
    apply Fin.ext
    exact congrArg (fun a => (a.2 i).val) h
  subst g
  rfl

instance wordFinite (n : ℕ) : Finite (Word n) :=
  Finite.of_injective wordEncoding (wordEncoding_injective n)

theorem succAbove_value {n : ℕ} (i : Fin (n+1)) (a : Fin n) :
    (i.succAbove a).val = a.val ∨ (i.succAbove a).val = a.val + 1 := by
  by_cases h : a.castSucc < i
  · left
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · right
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    rfl

theorem succAbove_succ {n : ℕ} {i : Fin (n+1)} {a : Fin n} (h : i < a.succ) :
    i.succAbove a = a.succ :=
  Fin.succAbove_of_lt_succ i a h

/-- An increasing choice of all but one position is determined by the omitted position. -/
theorem positions_are_gap {n : ℕ} (f : Fin n → Fin (n+1)) (hf : StrictMono f) :
    ∃ gap : Fin (n+1), f = gap.succAbove := by
  classical
  let s : Finset (Fin (n+1)) := Finset.univ.image f
  have hs : s.card = n := by
    simp [s, Finset.card_image_of_injective _ hf.injective]
  have hc : sᶜ.card = 1 := by rw [Finset.card_compl, hs]; simp
  obtain ⟨gap, hgap⟩ := Finset.card_eq_one.mp hc
  refine ⟨gap, hf.range_inj_of_wellFoundedLT (Fin.strictMono_succAbove gap) |>.mp ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    apply Fin.exists_succAbove_eq
    intro h
    have hm : f i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [h] at hm
    have hn : gap ∈ sᶜ := by rw [hgap]; simp
    exact (Finset.mem_compl.mp hn) hm
  · rintro ⟨i, rfl⟩
    have hm : gap.succAbove i ∈ s := by
      by_contra hn
      have hn' : gap.succAbove i ∈ sᶜ := Finset.mem_compl.mpr hn
      rw [hgap, Finset.mem_singleton] at hn'
      exact Fin.succAbove_ne gap i hn'
    simpa [s] using hm


theorem insert_surj {m k : ℕ} {p : Fin m → Fin k} (hp : Surjective p)
    (i : Fin (m+1)) (x : Fin k) : Surjective (i.insertNth x p) := by
  intro y
  obtain ⟨a, ha⟩ := hp y
  exact ⟨i.succAbove a, by simpa using ha⟩

theorem insert_new_surj {m k : ℕ} {p : Fin m → Fin k} (hp : Surjective p)
    (i : Fin (m+1)) (x : Fin (k+1)) :
    Surjective (i.insertNth x (x.succAbove ∘ p)) := by
  intro y
  rcases Fin.eq_self_or_eq_succAbove x y with rfl | ⟨a, rfl⟩
  · exact ⟨i, Fin.insertNth_apply_same _ _ _⟩
  · obtain ⟨b, hb⟩ := hp a
    exact ⟨i.succAbove b, by simp [hb]⟩

/-- Insert an existing rank, preserving the full range of the pattern. -/
def oldHost {m : ℕ} (p : Word m) (a : Fin (m+1) × Fin p.1) : Hosts p := by
  refine ⟨⟨p.1, ⟨a.1.insertNth a.2 p.2.1, insert_surj p.2.2 _ _⟩⟩, ?_⟩
  refine ⟨a.1.succAbove, Fin.strictMono_succAbove _, ?_⟩
  intro i j _
  simp

/-- Insert a fresh rank and shift all ranks at or above it. -/
def newHost {m : ℕ} (p : Word m) (a : Fin (m+1) × Fin (p.1+1)) : Hosts p := by
  refine ⟨⟨p.1+1, ⟨a.1.insertNth a.2 (a.2.succAbove ∘ p.2.1),
    insert_new_surj p.2.2 _ _⟩⟩, ?_⟩
  refine ⟨a.1.succAbove, Fin.strictMono_succAbove _, ?_⟩
  intro i j _
  simp [(Fin.strictMono_succAbove a.2).lt_iff_lt, Fin.succAbove_right_injective.eq_iff]

abbrev ins {m : ℕ} {α : Type} (i : Fin (m+1)) (x : α) (f : Fin m → α) : Fin (m+1) → α := i.insertNth x f

theorem oldHost_word_eq {m : ℕ} {p : Word m} {a b : Fin (m+1) × Fin p.1}
    (h : oldHost p a = oldHost p b) :
    ins a.1 a.2 p.2.1 = ins b.1 b.2 p.2.1 := by
  have hh := congrArg Subtype.val h
  have he := Sigma.mk.inj_iff.mp hh
  exact congrArg Subtype.val (eq_of_heq he.2)

theorem newHost_word_eq {m : ℕ} {p : Word m} {a b : Fin (m+1) × Fin (p.1+1)}
    (h : newHost p a = newHost p b) :
    ins a.1 a.2 (a.2.succAbove ∘ p.2.1) =
      ins b.1 b.2 (b.2.succAbove ∘ p.2.1) := by
  have hh := congrArg Subtype.val h
  have he := Sigma.mk.inj_iff.mp hh
  exact congrArg Subtype.val (eq_of_heq he.2)

/-- Exclude insertions immediately after a copy of the inserted letter. -/
def oldBad {m : ℕ} (p : Word m) : Finset (Fin (m+1) × Fin p.1) :=
  Finset.univ.image (fun a : Fin m => (a.succ, p.2.1 a))

/-- Exclude either of the two adjacent ranks at the preceding position. -/
def newBad {m : ℕ} (p : Word m) : Finset (Fin (m+1) × Fin (p.1+1)) :=
  Finset.univ.image (fun a : Fin m × Bool =>
    (a.1.succ, if a.2 then (p.2.1 a.1).succ else (p.2.1 a.1).castSucc))

abbrev oldGood {m : ℕ} (p : Word m) := {a : Fin (m+1) × Fin p.1 // a ∉ oldBad p}

abbrev newGood {m : ℕ} (p : Word m) := {a : Fin (m+1) × Fin (p.1+1) // a ∉ newBad p}

/-- A collision at two different gaps forces the later choice into the excluded set. -/
theorem oldGood_inj {m : ℕ} (p : Word m) :
    Injective (fun a : oldGood p => oldHost p a.1) := by
  intro a b h
  obtain ⟨⟨i,x⟩,ha⟩ := a
  obtain ⟨⟨j,y⟩,hb⟩ := b
  have he := oldHost_word_eq h
  change ins i x p.2.1 = ins j y p.2.1 at he
  have ruled : ∀ (i j : Fin (m+1)) (x y : Fin p.1),
      (j,y) ∉ oldBad p →
      ins i x p.2.1 = ins j y p.2.1 → i < j → False := by
    intro i j x y hj he hij
    have hj0 : j ≠ 0 := by
      intro h; subst j; exact (Fin.not_lt_zero _) hij
    let a := j.pred hj0
    have ha : a.succ = j := Fin.succ_pred _ _
    have hgap : i.succAbove a = j := by rw [succAbove_succ (by simpa [ha] using hij), ha]
    have hy : p.2.1 a = y := calc
      p.2.1 a = ins i x p.2.1 (i.succAbove a) := (@Fin.insertNth_apply_succAbove m (fun _ => Fin p.1) i x p.2.1 a).symm
      _ = ins j y p.2.1 j := by rw [hgap, he]
      _ = y := Fin.insertNth_apply_same _ _ _
    apply hj
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Prod.ext ha hy⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (ruled i j x y hb he hij)
  · subst j
    have hxy := congrFun he i
    simp at hxy
    subst y
    rfl
  · exact False.elim (ruled j i y x ha he.symm hij)

/-- The same collision argument applies after shifting the old ranks. -/
theorem newGood_inj {m : ℕ} (p : Word m) :
    Injective (fun a : newGood p => newHost p a.1) := by
  intro a b h
  obtain ⟨⟨i,x⟩,ha⟩ := a
  obtain ⟨⟨j,y⟩,hb⟩ := b
  have he := newHost_word_eq h
  change ins i x (x.succAbove ∘ p.2.1) =
    ins j y (y.succAbove ∘ p.2.1) at he
  have ruled : ∀ (i j : Fin (m+1)) (x y : Fin (p.1+1)),
      (j,y) ∉ newBad p →
      ins i x (x.succAbove ∘ p.2.1) =
      ins j y (y.succAbove ∘ p.2.1) → i < j → False := by
    intro i j x y hj he hij
    have hj0 : j ≠ 0 := by
      intro h; subst j; exact (Fin.not_lt_zero _) hij
    let a := j.pred hj0
    have ha : a.succ = j := Fin.succ_pred _ _
    have hgap : i.succAbove a = j := by rw [succAbove_succ (by simpa [ha] using hij), ha]
    have hy : x.succAbove (p.2.1 a) = y := calc
      x.succAbove (p.2.1 a) = ins i x (x.succAbove ∘ p.2.1) (i.succAbove a) :=
        (@Fin.insertNth_apply_succAbove m (fun _ => Fin (p.1+1)) i x (x.succAbove ∘ p.2.1) a).symm
      _ = ins j y (y.succAbove ∘ p.2.1) j := by rw [hgap, he]
      _ = y := Fin.insertNth_apply_same _ _ _
    rcases succAbove_value x (p.2.1 a) with h0 | h1
    · apply hj
      refine Finset.mem_image.mpr ⟨(a,false), Finset.mem_univ _, Prod.ext ha ?_⟩
      apply Fin.ext
      simp only [Bool.false_eq_true, ite_false, Fin.val_castSucc]
      rw [← hy, h0]
    · apply hj
      refine Finset.mem_image.mpr ⟨(a,true), Finset.mem_univ _, Prod.ext ha ?_⟩
      apply Fin.ext
      simp only [ite_true, Fin.val_succ]
      rw [← hy, h1]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (ruled i j x y hb he hij)
  · subst j
    have hxy := congrFun he i
    simp at hxy
    subst y
    rfl
  · exact False.elim (ruled j i y x ha he.symm hij)


theorem ins_same {m : ℕ} {α : Type} (i : Fin (m+1)) (x : α) (p : Fin m → α) :
    ins i x p i = x := Fin.insertNth_apply_same _ _ _

theorem ins_succAbove {m : ℕ} {α : Type} (i : Fin (m+1)) (x : α) (p : Fin m → α) (a : Fin m) :
    ins i x p (i.succAbove a) = p a :=
  @Fin.insertNth_apply_succAbove m (fun _ => α) i x p a

theorem ins_adjacent {m : ℕ} {α : Type} (p : Fin m → α) (a : Fin m) :
    ins a.succ (p a) p = ins a.castSucc (p a) p := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove a.succ j with rfl | ⟨b,rfl⟩
  · have hh : a.castSucc.succAbove a = a.succ :=
      Fin.succAbove_of_le_castSucc _ _ (le_refl _)
    rw [ins_same, ← hh, ins_succAbove]
  · rw [ins_succAbove]
    rcases lt_trichotomy b a with h | rfl | h
    · have h1 : b.castSucc < a.succ := by simpa [Fin.lt_def] using (show b.val < a.val+1 by omega)
      have h2 : b.castSucc < a.castSucc := by simpa using h
      rw [Fin.succAbove_of_castSucc_lt _ _ h1,
          ← Fin.succAbove_of_castSucc_lt a.castSucc b h2, ins_succAbove]
    · have h1 : b.castSucc < b.succ := by simp [Fin.lt_def]
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, ins_same]
    · have h1 : a.succ ≤ b.castSucc := by simpa [Fin.le_def] using (show a.val+1 ≤ b.val by omega)
      have h2 : a.castSucc ≤ b.castSucc := by simpa using h.le
      rw [Fin.succAbove_of_le_castSucc _ _ h1,
          ← Fin.succAbove_of_le_castSucc a.castSucc b h2, ins_succAbove]

theorem oldHost_adjacent {m : ℕ} (p : Word m) (a : Fin m) :
    oldHost p (a.succ, p.2.1 a) = oldHost p (a.castSucc, p.2.1 a) := by
  apply Subtype.ext
  change @Sigma.mk ℕ (fun k => {w : Fin (m+1) → Fin k // Surjective w}) p.1 (⟨ins a.succ (p.2.1 a) p.2.1, _⟩ : {w : Fin (m+1) → Fin p.1 // Surjective w}) =
    @Sigma.mk ℕ (fun k => {w : Fin (m+1) → Fin k // Surjective w}) p.1 (⟨ins a.castSucc (p.2.1 a) p.2.1, _⟩ : {w : Fin (m+1) → Fin p.1 // Surjective w})
  apply Sigma.mk.inj_iff.mpr
  refine ⟨rfl, heq_of_eq (Subtype.ext (ins_adjacent p.2.1 a))⟩

/-- Moving a repeated-letter insertion left gives a representative outside the excluded set. -/
theorem oldHost_good_repr {m : ℕ} (p : Word m) (a : Fin (m+1) × Fin p.1) :
    ∃ b : oldGood p, oldHost p b.1 = oldHost p a := by
  obtain ⟨i,x⟩ := a
  generalize hn : i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hh : (i,x) ∈ oldBad p
    · obtain ⟨a, -, he⟩ := Finset.mem_image.mp hh
      have hi : a.succ = i := congrArg Prod.fst he
      have hx : p.2.1 a = x := congrArg Prod.snd he
      have hless : a.castSucc.val < n := by
        have hh' := congrArg Fin.val hi
        change a.val + 1 = i.val at hh'
        change a.val < n
        omega
      obtain ⟨b,hb⟩ := ih a.castSucc.val hless a.castSucc rfl
      refine ⟨b, hb.trans ?_⟩
      rw [← hi, ← hx]
      exact (oldHost_adjacent p a).symm
    · exact ⟨⟨(i,x),hh⟩,rfl⟩

theorem oldBad_card {m : ℕ} (p : Word m) : (oldBad p).card = m := by
  unfold oldBad
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Fin.succ_injective _ (congrArg Prod.fst h)

theorem newBad_card_le {m : ℕ} (p : Word m) : (newBad p).card ≤ 2*m := by
  unfold newBad
  calc
    _ ≤ (Finset.univ : Finset (Fin m × Bool)).card := Finset.card_image_le
    _ = 2*m := by simp [Nat.mul_comm]


theorem comparison_of_contains {m n : ℕ} {p : Word m} {w : Word n}
    {positions : Fin m → Fin n}
    (h : ∀ i j : Fin m, i < j →
      ((w.2.1 (positions i) < w.2.1 (positions j) ↔ p.2.1 i < p.2.1 j) ∧
       (w.2.1 (positions i) = w.2.1 (positions j) ↔ p.2.1 i = p.2.1 j))) :
    ∀ i j : Fin m,
      (w.2.1 (positions i) < w.2.1 (positions j) ↔ p.2.1 i < p.2.1 j) ∧
      (w.2.1 (positions i) = w.2.1 (positions j) ↔ p.2.1 i = p.2.1 j) := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · simp
  · obtain ⟨hlt,heq⟩ := h j i hij
    constructor
    · constructor
      · intro hw
        rcases lt_trichotomy (p.2.1 i) (p.2.1 j) with hp | hp | hp
        · exact hp
        · exact False.elim ((ne_of_gt hw) (heq.mpr hp.symm))
        · exact False.elim (lt_asymm hw (hlt.mpr hp))
      · intro hp
        rcases lt_trichotomy (w.2.1 (positions i)) (w.2.1 (positions j)) with hw | hw | hw
        · exact hw
        · exact False.elim ((ne_of_gt hp) (heq.mp hw.symm))
        · exact False.elim (lt_asymm hp (hlt.mp hw))
    · simpa [eq_comm] using heq

/-- A pattern occurrence induces an increasing map of the used ranks. -/
theorem rankMap_exists {m n : ℕ} {p : Word m} {w : Word n}
    {positions : Fin m → Fin n}
    (h : ∀ i j : Fin m, i < j →
      ((w.2.1 (positions i) < w.2.1 (positions j) ↔ p.2.1 i < p.2.1 j) ∧
       (w.2.1 (positions i) = w.2.1 (positions j) ↔ p.2.1 i = p.2.1 j))) :
    ∃ f : Fin p.1 → Fin w.1, StrictMono f ∧ ∀ i, f (p.2.1 i) = w.2.1 (positions i) := by
  classical
  have hc := comparison_of_contains h
  let select (a : Fin p.1) : Fin m := Classical.choose (p.2.2 a)
  have hs (a : Fin p.1) : p.2.1 (select a) = a := Classical.choose_spec (p.2.2 a)
  let f (a : Fin p.1) := w.2.1 (positions (select a))
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    apply (hc (select a) (select b)).1.mpr
    simpa [hs] using hab
  · intro i
    apply (hc (select (p.2.1 i)) i).2.mpr
    exact hs _

theorem rankMap_size {m : ℕ} {p : Word m} {w : Word (m+1)}
    {gap : Fin (m+1)} {f : Fin p.1 → Fin w.1} (hf : StrictMono f)
    (h : ∀ i, f (p.2.1 i) = w.2.1 (gap.succAbove i)) :
    w.1 = p.1 ∨ w.1 = p.1+1 := by
  have hLower : p.1 ≤ w.1 := by
    simpa using Fintype.card_le_of_injective f hf.injective
  let g : Option (Fin p.1) → Fin w.1 := fun a => match a with
    | none => w.2.1 gap
    | some a => f a
  have hg : Surjective g := by
    intro y
    obtain ⟨j,hj⟩ := w.2.2 y
    rcases Fin.eq_self_or_eq_succAbove gap j with rfl | ⟨i,rfl⟩
    · exact ⟨none,hj⟩
    · exact ⟨some (p.2.1 i), (h i).trans hj⟩
  have hUpper : w.1 ≤ p.1 + 1 := by
    simpa using Fintype.card_le_of_surjective g hg
  omega

theorem strictMono_same_rank {k : ℕ} (f : Fin k → Fin k) (hf : StrictMono f) :
    f = id := by
  have hSurj : Surjective f := Finite.injective_iff_surjective.mp hf.injective
  apply (hf.range_inj_of_wellFoundedLT strictMono_id).mp
  rw [Set.range_eq_univ.mpr hSurj, Set.range_id]

/-- Every containing host of length one larger arises by one of the two insertions. -/
theorem upper_repr {m : ℕ} (p : Word m) (w : Hosts p) :
    (∃ a : oldGood p, oldHost p a.val = w) ∨
      (∃ a : Fin (m+1) × Fin (p.1+1), newHost p a = w) := by
  obtain ⟨positions,hmono,hcomp⟩ := w.2
  obtain ⟨gap,rfl⟩ := positions_are_gap positions hmono
  obtain ⟨f,hf,hmap⟩ := rankMap_exists hcomp
  have hrank := rankMap_size hf hmap
  rcases w with ⟨⟨k,g,hg⟩,hw⟩
  rcases hrank with hk | hk
  · change k = p.1 at hk
    subst k
    have hf' := strictMono_same_rank f hf
    subst f
    have he : ins gap (g gap) p.2.1 = g := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove gap j with rfl | ⟨i,rfl⟩
      · exact ins_same _ _ _
      · rw [ins_succAbove]
        exact hmap i
    left
    obtain ⟨a,ha⟩ := oldHost_good_repr p (gap,g gap)
    refine ⟨a,ha.trans ?_⟩
    apply Subtype.ext
    exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Subtype.ext he)⟩
  · change k = p.1+1 at hk
    subst k
    obtain ⟨x,rfl⟩ := positions_are_gap f hf
    have hx : g gap = x := by
      obtain ⟨j,hj⟩ := hg x
      rcases Fin.eq_self_or_eq_succAbove gap j with rfl | ⟨i,rfl⟩
      · exact hj
      · exact False.elim (Fin.succAbove_ne x (p.2.1 i) ((hmap i).trans hj))
    have he : ins gap x (x.succAbove ∘ p.2.1) = g := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove gap j with rfl | ⟨i,rfl⟩
      · rw [ins_same, hx]
      · rw [ins_succAbove]
        exact hmap i
    right
    refine ⟨(gap,x),?_⟩
    apply Subtype.ext
    exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Subtype.ext he)⟩


theorem oldGood_card {m : ℕ} (p : Word m) :
    Nat.card (oldGood p) + m = (m+1)*p.1 := by
  classical
  let s := oldBad p
  have h := Finset.card_add_card_compl s
  rw [show s.card = m from oldBad_card p] at h
  have h2 : Nat.card (oldGood p) = sᶜ.card := by
    simp [oldGood, s, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simpa [s] using (Finset.card_compl s).symm
  rw [h2]
  simpa [Nat.add_comm] using h

theorem newGood_card_lower {m : ℕ} (p : Word m) :
    (m+1)*(p.1+1) ≤ Nat.card (newGood p) + 2*m := by
  classical
  let s := newBad p
  have h := Finset.card_add_card_compl s
  have h2 : Nat.card (newGood p) = sᶜ.card := by
    simp [newGood, s, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simpa [s] using (Finset.card_compl s).symm
  rw [h2]
  have h3 : s.card ≤ 2*m := newBad_card_le p
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- The lower bound counts the two disjoint injective families of choices. -/
theorem hosts_lower {m : ℕ} (p : Word m) :
    (m+1)*p.1 + (m+1)*(p.1+1) ≤ Nat.card (Hosts p) + 3*m := by
  let f : oldGood p ⊕ newGood p → Hosts p := Sum.elim (fun a => oldHost p a.val)
    (fun a => newHost p a.val)
  have hf : Injective f := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (oldGood_inj p h)
      | inr b =>
        have hr := congrArg (fun w : Hosts p => w.val.1) h
        change p.1 = p.1+1 at hr
        omega
    | inr a =>
      cases b with
      | inl b =>
        have hr := congrArg (fun w : Hosts p => w.val.1) h
        change p.1+1 = p.1 at hr
        omega
      | inr b => exact congrArg Sum.inr (newGood_inj p h)
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at hcard
  have h1 := oldGood_card p
  have h2 := newGood_card_lower p
  omega

/-- For the upper bound use every fresh-rank choice and one representative per old-rank host. -/
theorem hosts_upper {m : ℕ} (p : Word m) :
    Nat.card (Hosts p) + m ≤ (m+1)*p.1 + (m+1)*(p.1+1) := by
  let f : oldGood p ⊕ (Fin (m+1) × Fin (p.1+1)) → Hosts p :=
    Sum.elim (fun a => oldHost p a.val) (newHost p)
  have hf : Surjective f := by
    intro w
    rcases upper_repr p w with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact ⟨Sum.inl a,ha⟩
    · exact ⟨Sum.inr b,hb⟩
  have hcard := Nat.card_le_card_of_surjective f hf
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin] at hcard
  have h1 := oldGood_card p
  omega

/-- The resulting bounds for successive pattern maxima differ strictly. -/
theorem hosts_strict {m : ℕ} (p q : Word m) (hpq : p.1 < q.1) :
    Nat.card (Hosts p) < Nat.card (Hosts q) := by
  have hp := hosts_upper p
  have hq := hosts_lower q
  have he : (m+1)*(p.1+1) ≤ (m+1)*q.1 := Nat.mul_le_mul_left _ (by omega)
  have he2 : (m+1)*(p.1+2) ≤ (m+1)*(q.1+1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add] at he he2
  rw [Nat.mul_add] at hp hq
  omega

theorem hosts_and_avoiders {m : ℕ} (p : Word m) :
    Nat.card (Hosts p) + Nat.card {w : Word (m+1) // ¬ Contains p w} =
      Nat.card (Word (m+1)) := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (Contains p))

end CayleyMax
