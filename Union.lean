import Core

/-!
# The three-source covering identity

We keep *both* descriptions of a stopped segment. No multiplicity
correction for collinear duplicate rays is needed in the union.
-/
open OMA.S_oeis_a338423 OMA.Aux338423
namespace Square
open Classical
noncomputable section

/-- All vertices of the drawing, except for the four sources, are seen
by at least two different sources, hence by at least one of 0, 1 and 3. -/
theorem cover {n : ℕ} (hn : 0 < n) :
    vertices n = Set.range source ∪ (V n 0 ∪ V n 1 ∪ V n 3) := by
  have seen : ∀ {j : Fin 4} {k : Fin n} {z : ℂ}, z ∈ trace j k →
      z ∈ vertices n → z ∉ Set.range source → z ∈ V n j := by
    intro j k z h hv hs
    obtain ⟨t, hi, rfl⟩ := trace_int h hs
    exact ⟨k, t, vert_PT hi hv, rfl⟩
  have pick : ∀ (j : Fin 4) (z : ℂ), j ≠ 2 → z ∈ V n j →
      z ∈ V n 0 ∪ V n 1 ∪ V n 3 := by
    intro j z hj hz
    fin_cases j
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hz)
    · exact (hj rfl).elim
    · exact Or.inr hz
  have vertex : ∀ {j z}, z ∈ V n j → z ∈ vertices n := by
    rintro j z ⟨k, t, h, rfl⟩
    exact PT_vert h
  ext z
  constructor
  · intro h
    by_cases hs : z ∈ Set.range source
    · exact Or.inl hs
    right
    obtain ⟨i, j, k, l, hi, hj, hc⟩ := Or.resolve_left h hs
    by_cases h2 : i = 2
    · apply pick j z _ (seen hj h hs)
      intro hj2
      have he : i = j := h2.trans hj2.symm
      clear hj2
      subst j
      obtain ⟨t, ht, e⟩ := trace_int hi hs
      have hkl := no_same hn i k l t ht (e ▸ hj)
      subst l
      apply hc
      ring
    · exact pick i z h2 (seen hi h hs)
  · rintro (h | (h | h) | h)
    · exact Or.inl h
    · exact vertex h
    · exact vertex h
    · exact vertex h

theorem sep_sources (n : ℕ) :
    Disjoint (Set.range source) (V n 0 ∪ V n 1 ∪ V n 3) := by
  have dis : ∀ {j z}, z ∈ V n j → z ∉ Set.range source := by
    rintro j z ⟨k, t, h, rfl⟩
    exact h.1.ne
  apply Set.disjoint_left.mpr
  rintro z hz ((h|h)|h) <;> exact dis h hz

/-- Rotation about the centre acts without changing the ray parameter. -/
theorem rotate {n : ℕ} (hn : 0 < n) (a b : Fin 4) :
    (fun z => source b * z) '' V n a = V n (a + b) := by
  ext z
  constructor
  · rintro ⟨_, ⟨k,t,h,rfl⟩, rfl⟩
    exact ⟨k,t,PT_rot_le hn a b k h,(zf_rot hn a b k t).symm⟩
  · rintro ⟨k,t,h,rfl⟩
    rw [PT_rot hn (a + b) k, ← PT_rot hn a k] at h
    exact ⟨_, ⟨k,t,h,rfl⟩,(zf_rot hn a b k t).symm⟩

theorem one_rot {n : ℕ} (hn : 0 < n) (b : Fin 4) :
    (V n b).ncard = (V n 0).ncard := by
  have h := rotate hn 0 b
  rw [zero_add] at h
  rw [← h, Set.ncard_image_of_injective _ (mul_right_injective₀ (source_ne b))]

theorem two_rot {n : ℕ} (hn : 0 < n) (i j b : Fin 4) :
    (V n (i + b) ∩ V n (j + b)).ncard = (V n i ∩ V n j).ncard := by
  have inj : Function.Injective (fun z : ℂ => source b * z) :=
    mul_right_injective₀ (source_ne b)
  rw [← rotate hn i b, ← rotate hn j b, ← Set.image_inter inj, Set.ncard_image_of_injective _ inj]

/-- Count any specified subset along the rays from source 0.
The hypotheses are exact fibre descriptions and exclude the origin. -/
theorem rays_card {n : ℕ} (hn : 0 < n) (S : Set ℂ) (F : Fin n → Finset ℝ)
    (hf : ∀ k t, t ∈ F k ↔ t ∈ PT 0 k ∧ zf 0 k t ∈ S) :
    (V n 0 ∩ S).Finite ∧ (V n 0 ∩ S).ncard = ∑ k, (F k).card := by
  let A := Finset.univ.sigma F
  let f : (Σ _ : Fin n, ℝ) → ℂ := fun x => zf 0 x.1 x.2
  have mem : ∀ k t, (⟨k,t⟩ : Σ _ : Fin n, ℝ) ∈ A ↔
      t ∈ PT 0 k ∧ zf 0 k t ∈ S := by
    intro k t
    simp only [A, Finset.mem_sigma, Finset.mem_univ, true_and, hf]
  have eq : (↑(A.image f) : Set ℂ) = V n 0 ∩ S := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨k,t⟩, hk, rfl⟩
      obtain ⟨h,h'⟩ := (mem k t).1 hk
      exact ⟨⟨k,t,h,rfl⟩,h'⟩
    · rintro ⟨⟨k,t,h,rfl⟩,h'⟩
      exact ⟨⟨k,t⟩,(mem k t).2 ⟨h,h'⟩,rfl⟩
  have inj : Set.InjOn f (A : Set (Σ _ : Fin n, ℝ)) := by
    rintro ⟨k,t⟩ hk ⟨l,u⟩ hl he
    change zf 0 k t = zf 0 l u at he
    have hi := ((mem k t).1 hk).1.1
    have hj := ((mem l u).1 hl).1.1
    have hkl := no_same hn 0 k l t hi (he.symm ▸ hj.trace)
    subst l
    have htu := zf_inj 0 k he
    subst u
    rfl
  rw [← eq, Set.ncard_coe_finset, Finset.card_image_of_injOn inj]
  exact ⟨Finset.finite_toSet _, Finset.card_sigma _ _⟩

theorem one_card {n : ℕ} (hn : 0 < n) :
    (V n 0).Finite ∧ (V n 0).ncard = ∑ k : Fin n, (PP n k.val).card := by
  have h := rays_card hn Set.univ (fun k => PP n k.val) (by
    intro k t
    rw [← Finset.mem_coe, PP_PT hn k]
    simp)
  simpa using h

/-- Inclusion-exclusion on three consecutive sources, using quarter-turn symmetry. -/
theorem ie {n : ℕ} (hn : 0 < n) :
    (vertices n).ncard + (2 * (V n 0 ∩ V n 1).ncard + (V n 0 ∩ V n 2).ncard) =
    4 + 3 * (V n 0).ncard + (V n 0 ∩ (V n 1 ∩ V n 3)).ncard := by
  have fin : ∀ j, (V n j).Finite := by
    intro j
    have h := rotate hn 0 j
    rw [zero_add] at h
    rw [← h]
    exact (one_card hn).1.image _
  have h01 := Set.ncard_union_add_ncard_inter _ _ (fin 0) (fin 1)
  have h013 := Set.ncard_union_add_ncard_inter _ _ ((fin 0).union (fin 1)) (fin 3)
  have h03 := Set.ncard_union_add_ncard_inter (V n 0 ∩ V n 3) (V n 1 ∩ V n 3)
    ((fin 0).inter_of_left _) ((fin 1).inter_of_left _)
  rw [Set.union_inter_distrib_right] at h013
  rw [show V n 0 ∩ V n 3 ∩ (V n 1 ∩ V n 3) = V n 0 ∩ (V n 1 ∩ V n 3) from by
    ext; simp only [Set.mem_inter_iff]; tauto] at h03
  have ha : (V n 0 ∩ V n 3).ncard = (V n 0 ∩ V n 1).ncard := by
    rw [Set.inter_comm]; exact two_rot hn 0 1 3
  have hb : (V n 1 ∩ V n 3).ncard = (V n 0 ∩ V n 2).ncard := two_rot hn 0 2 1
  have hs : (Set.range source).ncard = 4 := by
    rw [Set.ncard_range_of_injective (show Function.Injective source from fun _ _ h => source_inj h)]
    simp
  rw [cover hn, Set.ncard_union_eq (sep_sources n) (Set.finite_range _) (((fin 0).union (fin 1)).union (fin 3)), hs]
  have h1 := one_rot hn 1
  have h3 := one_rot hn 3
  omega
end
end Square
