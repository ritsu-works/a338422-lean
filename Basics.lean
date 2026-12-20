/- Derived from lefttosolve2/open-math-agents (Apache-2.0).
   Original statement A338423 by @flash631, proof by @cdev9.
   Modified for A338422. See NOTICE for the file history. -/
import Rays
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def comp_part {X ι : Type} [TopologicalSpace X] [Finite ι] (s : Set X) (U C : ι → Set X)
    (hs : s = ⋃ i, U i) (hU : ∀ i, U i = s ∩ C i) (hC : ∀ i, IsClosed (C i))
    (disj : ∀ i j x, x ∈ U i → x ∈ U j → i = j) (conn : ∀ i, IsPreconnected (U i))
    (i : ι) (x : X) (hx : x ∈ U i) : connectedComponentIn s x = U i := by
  have hUs : ∀ i, U i ⊆ s := fun i => by rw [hU]; exact Set.inter_subset_left
  apply Set.Subset.antisymm
  · intro y hy
    have hys : y ∈ s := connectedComponentIn_subset _ _ hy
    by_contra hyU
    have hpre : IsPreconnected (connectedComponentIn s x) := isPreconnected_connectedComponentIn
    rw [isPreconnected_closed_iff] at hpre
    obtain ⟨z, hz, hz1, hz2⟩ := hpre (C i) (⋃ j : {j // j ≠ i}, C j) (hC i)
      (isClosed_iUnion_of_finite fun j => hC j) (by
        intro z hz
        have hzs := connectedComponentIn_subset _ _ hz
        have hz' := hzs
        rw [hs] at hz'
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz'
        rw [hU] at hj
        by_cases hji : j = i
        · left; rw [← hji]; exact hj.2
        · right; exact Set.mem_iUnion.2 ⟨⟨j, hji⟩, hj.2⟩)
      ⟨x, mem_connectedComponentIn (hUs i hx), by rw [hU] at hx; exact hx.2⟩
      ⟨y, hy, by
        rw [hs] at hys
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hys
        have hji : j ≠ i := fun h => hyU (h ▸ hj)
        rw [hU] at hj
        exact Set.mem_iUnion.2 ⟨⟨j, hji⟩, hj.2⟩⟩
    have hzs := connectedComponentIn_subset _ _ hz
    obtain ⟨⟨j, hji⟩, hj⟩ := Set.mem_iUnion.1 hz2
    exact hji (disj j i z (by rw [hU]; exact ⟨hzs, hj⟩) (by rw [hU]; exact ⟨hzs, hz1⟩))
  · exact (conn i).subset_connectedComponentIn hx (hUs i)

noncomputable def zf {n : ℕ} (j : Fin 4) (k : Fin n) (t : ℝ) : ℂ := source j + (t : ℂ) * direction j k

def IntT {n : ℕ} (j : Fin 4) (k : Fin n) (t : ℝ) : Prop :=
  0 < t ∧ ∀ (i : Fin 4) (u : ℝ), i ≠ j → 0 < u → u ≤ t → zf j k u ≠ source i

def cr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

def PT {n : ℕ} (j : Fin 4) (k : Fin n) : Set ℝ :=
  {t | IntT j k t ∧ ∃ (i : Fin 4) (l : Fin n), zf j k t ∈ trace i l ∧ cr (direction j k) (direction i l) ≠ 0}

def kept {n : ℕ} (r : Fin 4 × Fin n) : Prop :=
  8 * r.2.val ≠ 5 * n ∧ (2 * r.2.val ≠ n ∨ r.1.val < 2)

instance {n : ℕ} : DecidablePred (kept (n := n)) := fun r => by unfold kept; infer_instance

/-- unblocked ray -/
def Unb {n : ℕ} (j : Fin 4) (k : Fin n) : Prop :=
  ∀ (i : Fin 4) (u : ℝ), i ≠ j → 0 < u → zf j k u ≠ source i

def source_norm (j : Fin 4) : ‖source j‖ = 1 := by
  fin_cases j <;> simp [source]

def dir_norm {n : ℕ} (j : Fin 4) (k : Fin n) : ‖direction j k‖ = 1 := by
  simp only [direction, norm_mul, source_norm, one_mul]
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

def zf_iso {n : ℕ} (j : Fin 4) (k : Fin n) : Isometry (zf j k) := by
  apply Isometry.of_dist_eq
  intro a b
  simp only [zf, dist_add_left]
  rw [dist_eq_norm, ← sub_mul, norm_mul, dir_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.dist_eq, Real.norm_eq_abs]

def zf_inj {n : ℕ} (j : Fin 4) (k : Fin n) : Function.Injective (zf j k) := (zf_iso j k).injective

def zf_zero {n : ℕ} (j : Fin 4) (k : Fin n) : zf j k 0 = source j := by simp [zf]

def IntT.ne {n : ℕ} {j : Fin 4} {k : Fin n} {t : ℝ} (h : IntT j k t) : zf j k t ∉ Set.range source := by
  rintro ⟨i, hi⟩
  by_cases hij : i = j
  · rw [hij, ← zf_zero j k] at hi
    have := zf_inj j k hi; have := h.1; linarith
  · exact h.2 i t hij h.1 le_rfl hi.symm

def IntT.mono {n : ℕ} {j : Fin 4} {k : Fin n} {t u : ℝ} (h : IntT j k t) (hu : 0 < u) (hut : u ≤ t) :
    IntT j k u := ⟨hu, fun i v hi hv hvu => h.2 i v hi hv (hvu.trans hut)⟩

def IntT.trace {n : ℕ} {j : Fin 4} {k : Fin n} {t : ℝ} (h : IntT j k t) : zf j k t ∈ trace j k :=
  ⟨t, h.1.le, rfl, fun i u hi hu hut => h.2 i u hi hu hut.le⟩

def trace_int {n : ℕ} {j : Fin 4} {k : Fin n} {z : ℂ} (h : z ∈ trace j k) (hz : z ∉ Set.range source) :
    ∃ t, IntT j k t ∧ z = zf j k t := by
  obtain ⟨t, ht, e, hb⟩ := h
  have e' : z = zf j k t := e
  refine ⟨t, ⟨lt_of_le_of_ne ht ?_, ?_⟩, e'⟩
  · rintro rfl; rw [zf_zero] at e'; exact hz ⟨j, e'.symm⟩
  · intro i u hi hu hut
    rcases hut.lt_or_eq with h | h
    · exact hb i u hi hu h
    · rintro h2; rw [h, ← e'] at h2; exact hz ⟨i, h2.symm⟩

def PT_vert {n : ℕ} {j : Fin 4} {k : Fin n} {t : ℝ} (h : t ∈ PT j k) : zf j k t ∈ vertices n := by
  obtain ⟨h1, i, l, h2, h3⟩ := h
  exact Or.inr ⟨j, i, k, l, h1.trace, h2, h3⟩

def cr_par {u v w : ℂ} (hu : ‖u‖ = 1) (h1 : cr u v = 0) (h2 : cr u w = 0) : cr v w = 0 := by
  simp only [cr] at *
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; linarith
  have : (u.re * u.re + u.im * u.im) * (v.re * w.im - v.im * w.re) = 0 := by
    linear_combination (u.re * w.re + u.im * w.im) * (-h1) + (u.re * v.re + u.im * v.im) * h2
  rw [hu', one_mul] at this; exact this

def vert_PT {n : ℕ} {j : Fin 4} {k : Fin n} {t : ℝ} (hi : IntT j k t) (h : zf j k t ∈ vertices n) :
    t ∈ PT j k := by
  rcases h with h | ⟨i, i', l, l', h1, h2, h3⟩
  · exact absurd h hi.ne
  · refine ⟨hi, ?_⟩
    by_contra hc
    push Not at hc
    exact h3 (cr_par (dir_norm j k) (hc i l h1) (hc i' l' h2))

section main

abbrev Idx {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) : Type :=
  Σ r : {r : Fin 4 × Fin n // kept r}, {p : ℝ // p ∈ insert 0 (P r.1)}

def Uset {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : Set ℝ :=
  {t | x.2.1 < t ∧ IntT x.1.1.1 x.1.1.2 t ∧ t ∉ P x.1.1 ∧ ∀ q ∈ P x.1.1, x.2.1 < q → t < q}

def Cset {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : Set ℝ :=
  {t | x.2.1 ≤ t ∧ ∀ q ∈ P x.1.1, x.2.1 < q → t ≤ q}

def memP {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) (r : Fin 4 × Fin n) (t : ℝ) : t ∈ P r ↔ t ∈ PT r.1 r.2 := by
  rw [← hP]; rfl

def s_eq {n : ℕ} (hpart : ∀ (j : Fin 4) (k : Fin n) (t : ℝ), IntT j k t → ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) : drawing n \ vertices n = ⋃ x : Idx P, zf x.1.1.1 x.1.1.2 '' Uset P x := by
  ext z
  constructor
  · rintro ⟨⟨j, k, hz⟩, hv⟩
    obtain ⟨t, ht, rfl⟩ := trace_int hz (fun h => hv (Or.inl h))
    obtain ⟨j', k', t', hk, hi, e⟩ := hpart j k t ht
    rw [e] at hv ⊢
    have hnP : t' ∉ P (j', k') := fun h => hv (PT_vert ((memP P hP _ _).1 h))
    obtain ⟨p, hp, hpm⟩ := Finset.exists_max_image ((insert 0 (P (j', k'))).filter (· < t')) id
      ⟨0, by simp [hi.1]⟩
    simp only [Finset.mem_filter] at hp hpm
    refine Set.mem_iUnion.2 ⟨⟨⟨(j', k'), hk⟩, ⟨p, hp.1⟩⟩, t', ⟨hp.2, hi, hnP, ?_⟩, rfl⟩
    intro q hq hpq
    by_contra hc
    have hne : q ≠ t' := fun h => hnP (h ▸ hq)
    have := hpm q ⟨Finset.mem_insert_of_mem hq, lt_of_le_of_ne (not_lt.1 hc) hne⟩
    simp at this hpq; linarith
  · intro hz
    obtain ⟨⟨⟨⟨j, k⟩, hk⟩, p⟩, t, ⟨h1, h2, h3, h4⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ⟨⟨j, k, h2.trace⟩, fun hv => h3 ((memP P hP _ _).2 (vert_PT h2 hv))⟩

def U_eq {n : ℕ} (hpart : ∀ (j : Fin 4) (k : Fin n) (t : ℝ), IntT j k t → ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) (x : Idx P) : zf x.1.1.1 x.1.1.2 '' Uset P x =
    (drawing n \ vertices n) ∩ zf x.1.1.1 x.1.1.2 '' (Cset P x ∩ {t | zf x.1.1.1 x.1.1.2 t ∈ trace x.1.1.1 x.1.1.2}) := by
  ext z
  constructor
  · intro hz
    refine ⟨by rw [s_eq hpart P hP]; exact Set.mem_iUnion.2 ⟨x, hz⟩, ?_⟩
    obtain ⟨t, ⟨h1, h2, h3, h4⟩, rfl⟩ := hz
    exact ⟨t, ⟨⟨h1.le, fun q hq hpq => (h4 q hq hpq).le⟩, h2.trace⟩, rfl⟩
  · rintro ⟨⟨hd, hv⟩, t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    obtain ⟨t', ht', e⟩ := trace_int h3 (fun h => hv (Or.inl h))
    rw [← zf_inj _ _ e] at ht'
    have hnP : t ∉ P x.1.1 := fun h => hv (PT_vert ((memP P hP _ _).1 h))
    refine ⟨t, ⟨lt_of_le_of_ne h1 ?_, ht', hnP, fun q hq hpq => lt_of_le_of_ne (h2 q hq hpq) ?_⟩, rfl⟩
    · intro h
      have := x.2.2
      rw [h, Finset.mem_insert] at this
      rcases this with h0 | h0
      · have := ht'.1; linarith
      · exact hnP h0
    · rintro rfl; exact hnP hq

def closedC {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : IsClosed
    (zf x.1.1.1 x.1.1.2 '' (Cset P x ∩ {t | zf x.1.1.1 x.1.1.2 t ∈ trace x.1.1.1 x.1.1.2})) := by
  apply (zf_iso _ _).isClosedEmbedding.isClosedMap
  have : (Cset P x ∩ {t | zf x.1.1.1 x.1.1.2 t ∈ trace x.1.1.1 x.1.1.2}) =
      Set.Ici x.2.1 ∩ (⋂ q ∈ P x.1.1, ⋂ (_ : x.2.1 < q), Set.Iic q) ∩ (Set.Ici 0 ∩
       ⋂ (i : Fin 4) (u : ℝ) (_ : i ≠ x.1.1.1) (_ : 0 < u) (_ : zf x.1.1.1 x.1.1.2 u = source i), Set.Iic u) := by
    ext t
    simp only [Cset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_iInter, Set.mem_Iic]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨u, hu, e, hb⟩
      have : t = u := zf_inj _ _ e
      subst this
      exact ⟨hu, fun i v hi hv e => by by_contra hc; exact hb i v hi hv (not_le.1 hc) e⟩
    · rintro ⟨h0, hb⟩
      exact ⟨t, h0, rfl, fun i u hi hu hut e => absurd (hb i u hi hu e) (not_le.2 hut)⟩
  rw [this]
  refine (isClosed_Ici.inter (isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Iic)).inter
    (isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Iic))

def preconnU {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : IsPreconnected (zf x.1.1.1 x.1.1.2 '' Uset P x) := by
  refine IsPreconnected.image ?_ _ (zf_iso _ _).continuous.continuousOn
  apply Set.OrdConnected.isPreconnected
  constructor
  rintro a ⟨a1, a2, a3, a4⟩ b ⟨b1, b2, b3, b4⟩ c ⟨hac, hcb⟩
  exact ⟨by linarith, b2.mono (a2.1.trans_le hac) hcb, fun h => by
    have := b4 c h (by linarith); linarith, fun q hq hpq => lt_of_le_of_lt hcb (b4 q hq hpq)⟩

def disjU {n : ℕ} (hover : ∀ (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ), kept (j, k) → kept (j', k') → IntT j k t → IntT j' k' t' → zf j k t = zf j' k' t' → cr (direction j k) (direction j' k') = 0 → j = j' ∧ k = k') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) (x y : Idx P) (z : ℂ) (hx : z ∈ zf x.1.1.1 x.1.1.2 '' Uset P x)
    (hy : z ∈ zf y.1.1.1 y.1.1.2 '' Uset P y) : x = y := by
  obtain ⟨t, ⟨a1, a2, a3, a4⟩, rfl⟩ := hx
  obtain ⟨u, ⟨b1, b2, b3, b4⟩, e⟩ := hy
  have hpar : cr (direction x.1.1.1 x.1.1.2) (direction y.1.1.1 y.1.1.2) = 0 := by
    by_contra hc
    exact a3 ((memP P hP _ _).2 ⟨a2, _, _, e ▸ b2.trace, hc⟩)
  obtain ⟨⟨⟨j, k⟩, hk⟩, ⟨p, hp⟩⟩ := x
  obtain ⟨⟨⟨j', k'⟩, hk'⟩, ⟨p', hp'⟩⟩ := y
  obtain ⟨h1, h2⟩ := hover j j' k k' t u hk hk' a2 b2 e.symm hpar
  subst h1 h2
  have hut := zf_inj _ _ e
  subst hut
  simp only at a1 a4 b1 b4 a2 a3
  have : p = p' := by
    rcases lt_trichotomy p p' with h | h | h
    · rcases Finset.mem_insert.1 hp' with h0 | h0
      · rcases Finset.mem_insert.1 hp with h3 | h3
        · linarith
        · have := ((memP P hP _ _).1 h3).1.1; linarith
      · have := a4 p' h0 h; linarith
    · exact h
    · rcases Finset.mem_insert.1 hp with h0 | h0
      · rcases Finset.mem_insert.1 hp' with h3 | h3
        · linarith
        · have := ((memP P hP _ _).1 h3).1.1; linarith
      · have := b4 p h0 h; linarith
  subst this
  rfl

def gap (F : Set ℝ) (hF : F.Finite) (p : ℝ) : ∃ T, p < T ∧ ∀ q ∈ F, p < q → T ≤ q := by
  have hf : (F ∩ Set.Ioi p).Finite := hF.subset Set.inter_subset_left
  rcases (F ∩ Set.Ioi p).eq_empty_or_nonempty with h | h
  · exact ⟨p + 1, by linarith, fun q hq hpq => by
      have : q ∈ F ∩ Set.Ioi p := ⟨hq, hpq⟩
      rw [h] at this; exact absurd this (Set.notMem_empty _)⟩
  · obtain ⟨T, hT, hm⟩ := Set.exists_min_image _ id hf h
    exact ⟨T, hT.2, fun q hq hpq => hm q ⟨hq, hpq⟩⟩

def nonemptyU {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) (x : Idx P) : (Uset P x).Nonempty := by
  obtain ⟨⟨⟨j, k⟩, hk⟩, ⟨p, hp⟩⟩ := x
  have hB : (zf j k ⁻¹' Set.range source).Finite := (Set.finite_range source).preimage (zf_inj j k).injOn
  obtain ⟨T, hT, hTF⟩ := gap ((P (j, k) : Set ℝ) ∪ zf j k ⁻¹' Set.range source)
    ((P (j, k)).finite_toSet.union hB) p
  obtain ⟨t, h1, h2⟩ := exists_between hT
  have hpp : p = 0 ∨ IntT j k p := by
    rcases Finset.mem_insert.1 hp with h | h
    · exact Or.inl h
    · exact Or.inr ((memP P hP _ _).1 h).1
  have hp0 : 0 ≤ p := by rcases hpp with h | h; exacts [h.ge, h.1.le]
  refine ⟨t, h1, ⟨by linarith, fun i u hi hu hut e => ?_⟩, fun h => ?_, fun q hq hpq => ?_⟩
  · rcases le_or_gt u p with h | h
    · rcases hpp with h0 | h0
      · linarith
      · exact h0.2 i u hi hu h e
    · have := hTF u (Or.inr ⟨i, e.symm⟩) h; linarith
  · have := hTF t (Or.inl h) h1; linarith
  · exact h2.trans_le (hTF q (Or.inl hq) hpq)

def rayEdges_eq {n : ℕ} (hpart : ∀ (j : Fin 4) (k : Fin n) (t : ℝ), IntT j k t → ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t') (hover : ∀ (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ), kept (j, k) → kept (j', k') → IntT j k t → IntT j' k' t' → zf j k t = zf j' k' t' → cr (direction j k) (direction j' k') = 0 → j = j' ∧ k = k') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) : rayEdges n = Set.range (fun x : Idx P => zf x.1.1.1 x.1.1.2 '' Uset P x) := by
  have key := comp_part (drawing n \ vertices n) (fun x : Idx P => zf x.1.1.1 x.1.1.2 '' Uset P x) _
    (s_eq hpart P hP) (U_eq hpart P hP) (closedC P) (disjU hover P hP) (preconnU P)
  ext e
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := hz
    rw [s_eq hpart P hP] at hz'
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hz'
    exact ⟨x, (key x z hx).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := nonemptyU P hP x
    refine ⟨zf x.1.1.1 x.1.1.2 t, ?_, key x _ ⟨t, ht, rfl⟩⟩
    rw [s_eq hpart P hP]; exact Set.mem_iUnion.2 ⟨x, t, ht, rfl⟩

def U_inj {n : ℕ} (hover : ∀ (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ), kept (j, k) → kept (j', k') → IntT j k t → IntT j' k' t' → zf j k t = zf j' k' t' → cr (direction j k) (direction j' k') = 0 → j = j' ∧ k = k') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) : Function.Injective (fun x : Idx P => zf x.1.1.1 x.1.1.2 '' Uset P x) := by
  intro x y h
  obtain ⟨t, ht⟩ := nonemptyU P hP x
  exact disjU hover P hP x y (zf x.1.1.1 x.1.1.2 t) ⟨t, ht, rfl⟩ (by
    have : zf x.1.1.1 x.1.1.2 t ∈ zf x.1.1.1 x.1.1.2 '' Uset P x := ⟨t, ht, rfl⟩
    have h' : zf x.1.1.1 x.1.1.2 '' Uset P x = zf y.1.1.1 y.1.1.2 '' Uset P y := h
    rw [h'] at this; exact this)

def bdd_iff {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : Bornology.IsBounded (zf x.1.1.1 x.1.1.2 '' Uset P x) ↔
    ¬ (Unb x.1.1.1 x.1.1.2 ∧ ∀ q ∈ P x.1.1, q ≤ x.2.1) := by
  constructor
  · rintro hb ⟨hu, hm⟩
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    set t := max 0 x.2.1 + max R 0 + 2
    have h1 := le_max_left 0 x.2.1
    have h2 := le_max_right 0 x.2.1
    have h3 := le_max_left R 0
    have h4 := le_max_right R 0
    have ht0 : 0 < t := by positivity
    have ht : t ∈ Uset P x := by
      refine ⟨by simp only [t]; linarith, ⟨ht0, fun i u hi hu0 _ => hu i u hi hu0⟩, fun h => ?_, fun q hq h => ?_⟩
      · have := hm _ h; simp only [t] at this; linarith
      · have := hm _ hq; linarith
    have := hR ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff] at this
    have h5 : dist (zf x.1.1.1 x.1.1.2 t) (zf x.1.1.1 x.1.1.2 0) = t := by
      rw [(zf_iso _ _).dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht0]
    rw [zf_zero, dist_eq_norm] at h5
    have h6 := norm_sub_le (zf x.1.1.1 x.1.1.2 t) (source x.1.1.1)
    rw [h5, source_norm] at h6
    simp only [t] at h6 this; linarith
  · intro h
    have : ∃ T, ∀ t ∈ Uset P x, t ≤ T := by
      rw [not_and_or] at h
      rcases h with h | h
      · simp only [Unb] at h
        push Not at h
        obtain ⟨i, u, hi, hu, e⟩ := h
        exact ⟨u, fun t ht => by by_contra hc; exact ht.2.1.2 i u hi hu (not_le.1 hc).le e⟩
      · push Not at h
        obtain ⟨q, hq, hpq⟩ := h
        exact ⟨q, fun t ht => (ht.2.2.2 q hq hpq).le⟩
    obtain ⟨T, hT⟩ := this
    refine ((isCompact_Icc (a := (0:ℝ)) (b := T)).image (zf_iso x.1.1.1 x.1.1.2).continuous).isBounded.subset ?_
    exact Set.image_mono fun t ht => ⟨ht.2.1.1.le, hT t ht⟩

open Classical in
def edgeCount_eq {n : ℕ} (hpart : ∀ (j : Fin 4) (k : Fin n) (t : ℝ), IntT j k t → ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t') (hover : ∀ (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ), kept (j, k) → kept (j', k') → IntT j k t → IntT j' k' t' → zf j k t = zf j' k' t' → cr (direction j k) (direction j' k') = 0 → j = j' ∧ k = k') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) : edgeCount n = (∑ r : Fin 4 × Fin n, if kept r then (P r).card + 1 else 0) +
    (Finset.univ.filter (fun r : Fin 4 × Fin n => kept r ∧ Unb r.1 r.2)).card := by
  have hfin : (rayEdges n).Finite := by rw [rayEdges_eq hpart hover P hP]; exact Set.finite_range _
  have hc1 : (rayEdges n).ncard = ∑ r : Fin 4 × Fin n, if kept r then (P r).card + 1 else 0 := by
    rw [rayEdges_eq hpart hover P hP, ← Set.image_univ, Set.ncard_image_of_injective _ (U_inj hover P hP),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_filter]
    simp only [Fintype.card_coe]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun r : Fin 4 × Fin n => kept r)) (p := kept) (by simp)
      (fun r => (insert 0 (P r) : Finset ℝ).card)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_insert_of_notMem]
    intro h; have := ((memP P hP _ _).1 h).1.1; linarith
  have hc2 : {e ∈ rayEdges n | ¬ Bornology.IsBounded e}.ncard =
      (Finset.univ.filter (fun r : Fin 4 × Fin n => kept r ∧ Unb r.1 r.2)).card := by
    have e1 : {e ∈ rayEdges n | ¬ Bornology.IsBounded e} =
        (fun x : Idx P => zf x.1.1.1 x.1.1.2 '' Uset P x) '' {x | Unb x.1.1.1 x.1.1.2 ∧ ∀ q ∈ P x.1.1, q ≤ x.2.1} := by
      rw [rayEdges_eq hpart hover P hP]
      ext e
      constructor
      · rintro ⟨⟨x, rfl⟩, h⟩
        rw [bdd_iff, not_not] at h
        exact ⟨x, h, rfl⟩
      · rintro ⟨x, h, rfl⟩
        refine ⟨⟨x, rfl⟩, ?_⟩
        rw [bdd_iff, not_not]; exact h
    rw [e1, Set.ncard_image_of_injective _ (U_inj hover P hP), ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun x _ => x.1.1) ?_ ?_ ?_
    · rintro x ⟨h1, _⟩; simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
      exact ⟨x.1.2, h1⟩
    · rintro ⟨⟨r, hr⟩, ⟨p, hp⟩⟩ ⟨⟨r', hr'⟩, ⟨p', hp'⟩⟩ ⟨_, h1⟩ ⟨_, h2⟩ h
      simp only at h h1 h2
      subst h
      have hp00 : ∀ p ∈ insert 0 (P r), 0 ≤ p := fun p hp => by
        rcases Finset.mem_insert.1 hp with h | h
        · exact h.ge
        · exact ((memP P hP _ _).1 h).1.1.le
      have a1 : p ≤ p' := by
        rcases Finset.mem_insert.1 hp with h | h
        · rw [h]; exact hp00 _ hp'
        · exact h2 _ h
      have a2 : p' ≤ p := by
        rcases Finset.mem_insert.1 hp' with h | h
        · rw [h]; exact hp00 _ hp
        · exact h1 _ h
      have := le_antisymm a1 a2
      subst this; rfl
    · rintro r hr
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hr
      obtain ⟨p, hp, hm⟩ := Finset.exists_max_image (insert 0 (P r)) id ⟨0, by simp⟩
      exact ⟨⟨⟨r, hr.1⟩, ⟨p, hp⟩⟩, ⟨hr.2, fun q hq => hm q (Finset.mem_insert_of_mem hq)⟩, rfl⟩
  have hfin2 : {e ∈ rayEdges n | ¬ Bornology.IsBounded e}.Finite := hfin.subset (Set.sep_subset _ _)
  unfold edgeCount
  simp only
  rw [Set.ncard_union_eq ?_ (hfin.image _) (hfin2.image _), Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, hc1, hc2]
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
  exact absurd h (by simp)

end main
end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

noncomputable def sn (n : ℕ) (x : ℤ) : ℝ := Real.sin (Real.pi * x / (4 * n))
noncomputable def E (n : ℕ) (x : ℤ) : ℂ := Complex.exp (((Real.pi * x / (4 * n) : ℝ) : ℂ) * Complex.I)

def E_re (n : ℕ) (x : ℤ) : (E n x).re = Real.cos (Real.pi * x / (4 * n)) := by
  rw [E, Complex.exp_ofReal_mul_I_re]
def E_im (n : ℕ) (x : ℤ) : (E n x).im = Real.sin (Real.pi * x / (4 * n)) := by
  rw [E, Complex.exp_ofReal_mul_I_im]

def cr_E (n : ℕ) (x y : ℤ) : cr (E n x) (E n y) = sn n (y - x) := by
  simp only [cr, E_re, E_im, sn]
  rw [show Real.pi * ((y - x : ℤ) : ℝ) / (4 * n) = Real.pi * y / (4 * n) - Real.pi * x / (4 * n) by push_cast; grind,
    Real.sin_sub]; grind

def E_add (n : ℕ) (x y : ℤ) : E n (x + y) = E n x * E n y := by
  rw [E, E, E, ← Complex.exp_add]; congr 1; push_cast; grind

def E_norm (n : ℕ) (x : ℤ) : ‖E n x‖ = 1 := by rw [E, Complex.norm_exp_ofReal_mul_I]

section

def E_mul_n {n : ℕ} (hn : 0 < n) (m : ℤ) : E n (m * n) = Complex.exp (((Real.pi * m / 4 : ℝ) : ℂ) * Complex.I) := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [E]; congr 3; push_cast; field_simp

def E_source {n : ℕ} (hn : 0 < n) (j : Fin 4) : source j = E n (2 * j.val * n) := by
  rw [E_mul_n hn]
  have h (m : ℝ) (c s : ℝ) (h1 : Real.cos m = c) (h2 : Real.sin m = s) :
    Complex.exp ((m : ℂ) * Complex.I) = ⟨c, s⟩ := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, h1]
      · rw [Complex.exp_ofReal_mul_I_im, h2]
  fin_cases j
  · rw [h _ 1 0 (by simp) (by simp)]; rfl
  · rw [show Real.pi * ((2 * ((⟨1, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi / 2 by push_cast; grind,
      h _ 0 1 (by simp) (by simp)]; rfl
  · rw [show Real.pi * ((2 * ((⟨2, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi by push_cast; grind,
      h _ (-1) 0 (by simp) (by simp)]
    apply Complex.ext <;> simp [source]
  · rw [show Real.pi * ((2 * ((⟨3, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi / 2 + Real.pi by push_cast; grind,
      h _ 0 (-1) (by rw [Real.cos_add_pi]; simp) (by rw [Real.sin_add_pi]; simp)]
    apply Complex.ext <;> simp [source]

def dir_E {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) : direction j k = E n (2 * j.val * n + 8 * k.val) := by
  rw [E_add, ← E_source hn, direction]
  simp only [E]
  congr 2
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; grind

def E_eq_iff {n : ℕ} (hn : 0 < n) (x y : ℤ) : E n x = E n y ↔ (8 * (n : ℤ)) ∣ x - y := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [E, E, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : (x : ℂ) = y + 8 * n * m := by
      push_cast at hm
      have hI := Complex.I_ne_zero
      field_simp at hm
      linear_combination hm
    have : (x : ℤ) = y + 8 * n * m := by exact_mod_cast this
    grind
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : x = y + 8 * n * m := by grind
    subst this
    push_cast; field_simp; grind

def E_neg_iff {n : ℕ} (hn : 0 < n) (x y : ℤ) : E n x = - E n y ↔ (8 * (n : ℤ)) ∣ x - y - 4 * n := by
  have : E n (y + 4 * n) = - E n y := by
    rw [E_add, E_mul_n hn]
    push_cast
    rw [show (Real.pi : ℂ) * 4 / 4 * Complex.I = Real.pi * Complex.I by grind, Complex.exp_pi_mul_I]; grind
  rw [← this, E_eq_iff hn, sub_sub]

def sn_zero_iff {n : ℕ} (hn : 0 < n) (x : ℤ) : sn n x = 0 ↔ (4 * (n : ℤ)) ∣ x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sn, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hpi := Real.pi_ne_zero
    field_simp at hm
    have : (x : ℝ) = 4 * n * m := by grind
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast; field_simp

def sn_shift {n : ℕ} (hn : 0 < n) (x : ℤ) : sn n (x + 4 * n) = - sn n x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sn, sn, ← Real.sin_add_pi]; congr 1; push_cast; field_simp

def sn_pos_aux {n : ℕ} (hn : 0 < n) (x : ℤ) (h0 : 0 < x) (h1 : x < 4 * n) : 0 < sn n x := by
  have hn' : (0 : ℝ) < n := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0:ℝ) < x := by exact_mod_cast h0
    have := Real.pi_pos
    positivity
  · have : (x:ℝ) < 4 * n := by exact_mod_cast h1
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left this Real.pi_pos

def sn_pos_iff {n : ℕ} (hn : 0 < n) (x : ℤ) (h1 : -8 * (n:ℤ) < x) (h2 : x < 16 * n) :
    0 < sn n x ↔ (0 < x ∧ x < 4 * n) ∨ (8 * n < x ∧ x < 12 * n) ∨ (-8 * (n:ℤ) < x ∧ x < -4 * n) := by
  have s0 := sn_zero_iff hn x
  have pos : ∀ y : ℤ, 0 < y → y < 4 * n → 0 < sn n y := sn_pos_aux hn
  have sh : ∀ y : ℤ, sn n (y + 4 * n) = - sn n y := sn_shift hn
  have sh' : ∀ y : ℤ, sn n (y - 4 * n) = - sn n y := fun y => by
    have := sh (y - 4 * n); rw [sub_add_cancel] at this; grind
  have z : ∀ m : ℤ, x = m * (4 * n) → sn n x = 0 := fun m h => s0.2 ⟨m, by rw [h]; grind⟩
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  rcases lt_trichotomy x (-4 * n) with h | h | h
  · have := pos (x + 4 * n + 4 * n) (by lia) (by lia)
    rw [sh, sh] at this
    exact ⟨fun _ => by lia, fun _ => by grind⟩
  · have := z (-1) (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  rcases lt_trichotomy x 0 with h | h | h
  · have := pos (x + 4 * n) (by lia) (by lia)
    rw [sh] at this
    exact ⟨fun _ => by grind, fun _ => by lia⟩
  · have := z 0 (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  rcases lt_trichotomy x (4 * n) with h | h | h
  · exact ⟨fun _ => by lia, fun _ => pos x (by lia) (by lia)⟩
  · have := z 1 (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  rcases lt_trichotomy x (8 * n) with h | h | h
  · have := pos (x - 4 * n) (by lia) (by lia)
    rw [sh'] at this
    exact ⟨fun _ => by grind, fun _ => by lia⟩
  · have := z 2 (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  rcases lt_trichotomy x (12 * n) with h | h | h
  · have := pos (x - 4 * n - 4 * n) (by lia) (by lia)
    rw [sh', sh'] at this
    exact ⟨fun _ => by lia, fun _ => by grind⟩
  · have := z 3 (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  · have := pos (x - 4 * n - 4 * n - 4 * n) (by lia) (by lia)
    rw [sh', sh', sh'] at this
    exact ⟨fun _ => by grind, fun _ => by lia⟩

def sn_neg_iff {n : ℕ} (hn : 0 < n) (x : ℤ) (h1 : -8 * (n:ℤ) < x) (h2 : x < 12 * n) :
    sn n x < 0 ↔ (-4 * (n:ℤ) < x ∧ x < 0) ∨ (4 * n < x ∧ x < 8 * n) := by
  have := sn_shift hn x
  have h3 := sn_pos_iff hn (x + 4 * n) (by lia) (by lia)
  rw [this] at h3
  rw [← neg_pos, h3]; lia
end

noncomputable def rr (d : Fin 4) : ℝ := if d = 2 then 2 else √2

def rr_pos (d : Fin 4) : 0 < rr d := by unfold rr; split_ifs <;> positivity

def source_mul (i j : Fin 4) : source (i + j) = source i * source j := by
  fin_cases i <;> fin_cases j <;> simp [source]

def source_inj {i j : Fin 4} (h : source i = source j) : i = j := by
  revert h
  fin_cases i <;> fin_cases j <;> norm_num [source, Complex.ext_iff]

def source_ne (j : Fin 4) : source j ≠ 0 := fun h => by
  have := source_norm j; rw [h] at this; simp at this

section

def source_sub_one {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) : source d - 1 = rr d * E n ((2 + d.val) * n) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, E_mul_n hn, Complex.exp_ofReal_mul_I_re]
    fin_cases d
    · exact absurd rfl hd
    · rw [show Real.pi * ((2 + ((⟨1, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi - Real.pi / 4 by push_cast; grind,
        Real.cos_pi_sub, Real.cos_pi_div_four]
      simp [source, rr]; grind
    · rw [show Real.pi * ((2 + ((⟨2, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi by push_cast; grind, Real.cos_pi]
      simp [source, rr]; norm_num
    · rw [show Real.pi * ((2 + ((⟨3, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi / 4 + Real.pi by push_cast; grind,
        Real.cos_add_pi, Real.cos_pi_div_four]
      simp [source, rr]; grind
  · rw [Complex.im_ofReal_mul, E_mul_n hn, Complex.exp_ofReal_mul_I_im]
    fin_cases d
    · exact absurd rfl hd
    · rw [show Real.pi * ((2 + ((⟨1, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi - Real.pi / 4 by push_cast; grind,
        Real.sin_pi_sub, Real.sin_pi_div_four]
      simp [source, rr]; grind
    · rw [show Real.pi * ((2 + ((⟨2, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi by push_cast; grind, Real.sin_pi]
      simp [source]
    · rw [show Real.pi * ((2 + ((⟨3, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi / 4 + Real.pi by push_cast; grind,
        Real.sin_add_pi, Real.sin_pi_div_four]
      simp [source, rr]; grind

/-- difference of sources -/
def source_sub {n : ℕ} (hn : 0 < n) (j d : Fin 4) (hd : d ≠ 0) :
    source (j + d) - source j = rr d * E n (2 * j.val * n + (2 + d.val) * n) := by
  rw [E_add, ← E_source hn, source_mul]
  linear_combination source j * source_sub_one hn d hd

def dir_rot {n : ℕ} (i j : Fin 4) (k : Fin n) : direction (i + j) k = source j * direction i k := by
  simp only [direction, source_mul]; grind

def zf_rot {n : ℕ} (hn : 0 < n) (i j : Fin 4) (k : Fin n) (t : ℝ) : zf (i + j) k t = source j * zf i k t := by
  simp only [zf, dir_rot, source_mul]; grind

def zf_hit {n : ℕ} (hn : 0 < n) (j d : Fin 4) (hd : d ≠ 0) (k : Fin n) (u : ℝ) (hu : 0 < u) :
    zf j k u = source (j + d) ↔ 8 * k.val = (2 + d.val) * n ∧ u = rr d := by
  have hs := source_sub hn j d hd
  have hz : zf j k u = source (j + d) ↔ (u : ℂ) * E n (2 * j.val * n + 8 * k.val) = rr d * E n (2 * j.val * n + (2 + d.val) * n) := by
    rw [← hs, zf, dir_E hn]; constructor <;> intro h <;> linear_combination h
  rw [hz]
  constructor
  · intro h
    have h1 : u = rr d := by
      have := congrArg norm h
      rwa [norm_mul, norm_mul, E_norm, E_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (rr_pos d).le] at this
    refine ⟨?_, h1⟩
    rw [h1] at h
    have h2 := mul_left_cancel₀ (by exact_mod_cast (rr_pos d).ne') h
    rw [E_eq_iff hn] at h2
    obtain ⟨m, hm⟩ := h2
    have hk := k.2
    have hd1 : d.val ≤ 3 := by lia
    have hn' : (0:ℤ) < n := by exact_mod_cast hn
    have hb1 : ((2 + d.val : ℕ) : ℤ) * n ≤ 5 * n := by gcongr; omega
    have hb0 : 0 ≤ ((2 + d.val : ℕ) : ℤ) * n := by positivity
    have e : (8 * (k.val : ℤ)) - ((2 + d.val : ℕ) : ℤ) * n = 8 * n * m := by push_cast; grind
    have hm1 : m < 1 := by
      by_contra hc
      have : 8 * (n:ℤ) * 1 ≤ 8 * n * m := by gcongr; lia
      omega
    have hm2 : -1 < m := by
      by_contra hc
      have : 8 * (n:ℤ) * m ≤ 8 * n * (-1) := by gcongr; lia
      lia
    have : m = 0 := by lia
    subst this
    have : (8 * (k.val : ℤ)) = ((2 + d.val : ℕ) : ℤ) * n := by grind
    exact_mod_cast this
  · rintro ⟨h1, rfl⟩
    have : (8 * (k.val : ℤ)) = (2 + d.val) * n := by exact_mod_cast h1
    rw [this]

def fin4_sub (i j : Fin 4) : i = j + (i - j) := by simp

def IntT_iff {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) (t : ℝ) : IntT j k t ↔
    0 < t ∧ ∀ d : Fin 4, d ≠ 0 → 8 * k.val = (2 + d.val) * n → t < rr d := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun d hd hk => ?_⟩
    by_contra hc
    exact h (j + d) (rr d) (by simpa using hd) (rr_pos d) (not_lt.1 hc) ((zf_hit hn j d hd k _ (rr_pos d)).2 ⟨hk, rfl⟩)
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun i u hi hu hut e => ?_⟩
    have hd : i - j ≠ 0 := sub_ne_zero.2 hi
    rw [fin4_sub i j, zf_hit hn j _ hd k u hu] at e
    have := h _ hd e.1
    grind [e.2]

def Unb_iff {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) : Unb j k ↔ 8 * k.val ≠ 3 * n ∧ 8 * k.val ≠ 4 * n ∧ 8 * k.val ≠ 5 * n := by
  constructor
  · intro h
    have key : ∀ d : Fin 4, d ≠ 0 → 8 * k.val ≠ (2 + d.val) * n := fun d hd e =>
      h (j + d) (rr d) (by simpa using hd) (rr_pos d) ((zf_hit hn j d hd k _ (rr_pos d)).2 ⟨e, rfl⟩)
    exact ⟨key 1 (by decide), key 2 (by decide), key 3 (by decide)⟩
  · rintro ⟨h1, h2, h3⟩ i u hi hu e
    have hd : i - j ≠ 0 := sub_ne_zero.2 hi
    rw [fin4_sub i j, zf_hit hn j _ hd k u hu] at e
    generalize i - j = d at hd e
    fin_cases d
    · exact hd rfl
    · exact h1 e.1
    · exact h2 e.1
    · exact h3 e.1

def hover_thm {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ) (hk : kept (j, k)) (hk' : kept (j', k'))
    (hi : IntT j k t) (hi' : IntT j' k' t')
    (e : zf j k t = zf j' k' t') (hc : cr (direction j k) (direction j' k') = 0) : j = j' ∧ k = k' := by
  have hpm : direction j' k' = direction j k ∨ direction j' k' = - direction j k := by
    rw [dir_E hn, dir_E hn] at hc ⊢
    rw [cr_E, sn_zero_iff hn] at hc
    obtain ⟨m, hm⟩ := hc
    rw [E_eq_iff hn, E_neg_iff hn, hm]
    rcases Int.even_or_odd' m with ⟨c, rfl | rfl⟩
    · left; exact ⟨c, by grind⟩
    · right; exact ⟨c, by grind⟩
  simp only [zf] at e
  by_cases hj : j = j'
  · subst hj
    refine ⟨rfl, ?_⟩
    rcases hpm with h | h
    · rw [dir_E hn, dir_E hn, E_eq_iff hn] at h
      obtain ⟨m, hm⟩ := h
      have := k.2; have := k'.2
      have e2 : (k'.val : ℤ) - k.val = n * m := by grind
      have hn' : (0:ℤ) < n := by exact_mod_cast hn
      have hm1 : m < 1 := by
        by_contra hc
        have : (n:ℤ) * 1 ≤ n * m := by gcongr; lia
        omega
      have hm2 : -1 < m := by
        by_contra hc
        have : (n:ℤ) * m ≤ n * (-1) := by gcongr; lia
        omega
      have : m = 0 := by lia
      subst this
      exact Fin.ext (by lia)
    · rw [h] at e
      have h3 : ((t + t' : ℝ) : ℂ) * direction j k = 0 := by push_cast; linear_combination e
      rcases mul_eq_zero.1 h3 with h4 | h4
      · have : t + t' = 0 := by exact_mod_cast h4
        have := hi.1; have := hi'.1; grind
      · have := dir_norm j k; rw [h4] at this; simp at this
  · exfalso
    rcases hpm with h | h
    · rw [h] at e
      rcases lt_trichotomy t t' with h1 | h1 | h1
      · refine hi'.2 j (t' - t) hj (by grind) (by have := hi.1; grind) ?_
        rw [zf, h]; push_cast; linear_combination -e
      · rw [h1] at e; exact hj (source_inj (add_right_cancel e))
      · refine hi.2 j' (t - t') (Ne.symm hj) (by grind) (by have := hi'.1; grind) ?_
        rw [zf]; push_cast; linear_combination e
    · rw [h] at e
      have hp : 0 < t + t' := by have := hi.1; have := hi'.1; grind
      have e1 : zf j k (t + t') = source (j + (j' - j)) := by
        rw [zf, ← fin4_sub]; push_cast; linear_combination e
      have e2 : zf j' k' (t + t') = source (j' + (j - j')) := by
        rw [zf, ← fin4_sub, h]; push_cast; linear_combination -e
      rw [zf_hit hn _ _ (sub_ne_zero.2 (Ne.symm hj)) _ _ hp] at e1
      rw [zf_hit hn _ _ (sub_ne_zero.2 hj) _ _ hp] at e2
      replace e1 := e1.1
      replace e2 := e2.1
      simp only [kept] at hk hk'
      have key : ∀ j j' : Fin 4, j ≠ j' → ((j' - j).val = 1 ∧ (j - j').val = 3) ∨
        ((j' - j).val = 2 ∧ (j - j').val = 2 ∧ (2 ≤ j.val ∨ 2 ≤ j'.val)) ∨ ((j' - j).val = 3 ∧ (j - j').val = 1) := by decide
      rcases key j j' hj with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ <;> rw [a] at e1 <;> rw [b] at e2 <;> lia

def hpart_thm {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) (t : ℝ) (hi : IntT j k t) :
    ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t' := by
  have core : ∀ (d : Fin 4) (hd : d ≠ 0) (k' : Fin n), 8 * k.val = (2 + d.val) * n → 8 * k'.val = (2 + (-d).val) * n →
      IntT (j + d) k' (rr d - t) ∧ zf j k t = zf (j + d) k' (rr d - t) := by
    intro d hd k' h1 h2
    have e1 := (zf_hit hn j d hd k _ (rr_pos d)).2 ⟨h1, rfl⟩
    have hr : rr (-d) = rr d := by
      have h2 : ∀ d : Fin 4, (-d = 2) ↔ d = 2 := by decide
      simp only [rr, h2]
    have e2 := (zf_hit hn (j + d) (-d) (neg_ne_zero.2 hd) k' _ (rr_pos _)).2 ⟨h2, rfl⟩
    rw [hr, add_neg_cancel_right] at e2
    have ht := ((IntT_iff hn _ _ _).1 hi).2 d hd h1
    simp only [zf] at e1 e2
    have hdd : (rr d : ℂ) * (direction j k + direction (j + d) k') = 0 := by linear_combination e1 + e2
    have hdd' : direction (j + d) k' = - direction j k := by
      rcases mul_eq_zero.1 hdd with h | h
      · exact absurd (by exact_mod_cast h) (rr_pos d).ne'
      · linear_combination h
    refine ⟨(IntT_iff hn _ _ _).2 ⟨by grind, fun d' hd' h' => ?_⟩, ?_⟩
    · have : d' = -d := by
        rw [h2] at h'
        have := Nat.eq_of_mul_eq_mul_right hn h'
        exact Fin.ext (by lia)
      rw [this, hr]; grind [hi.1]
    · simp only [zf, hdd']; push_cast; linear_combination e1
  by_cases hk : kept (j, k)
  · exact ⟨j, k, t, hk, hi, rfl⟩
  · simp only [kept, not_and_or, not_not, not_or, not_lt] at hk
    rcases hk with hk | ⟨hk, hj⟩
    · have hk3 : 8 * (3 * (n / 8)) = 3 * n := by lia
      obtain ⟨h1, h2⟩ := core 3 (by decide) ⟨3 * (n / 8), by lia⟩ hk (by exact hk3)
      refine ⟨_, _, _, ?_, h1, h2⟩
      simp only [kept]; constructor
      · lia
      · left; lia
    · obtain ⟨h1, h2⟩ := core 2 (by decide) k (by show 8 * k.val = 4 * n; lia) (by show 8 * k.val = 4 * n; lia)
      refine ⟨_, _, _, ?_, h1, h2⟩
      simp only [kept]; constructor
      · lia
      · right
        clear * - hj
        revert hj; fin_cases j <;> simp

def trace_rot {n : ℕ} (hn : 0 < n) (i j : Fin 4) (k : Fin n) (z : ℂ) (h : z ∈ trace i k) : source j * z ∈ trace (i + j) k := by
  obtain ⟨t, ht, e, hb⟩ := h
  refine ⟨t, ht, ?_, fun i' u hi hu hut e' => ?_⟩
  · rw [e, source_mul, dir_rot]; grind
  · refine hb (i' - j) u (fun h => hi (by rw [← h]; simp)) hu hut ?_
    have h1 : source j * source (-j) = 1 := by rw [← source_mul]; simp [source]
    have e2 : source (i' - j) = source (-j) * source i' := by rw [← source_mul, sub_eq_neg_add]
    rw [e2, ← e', source_mul, dir_rot]
    linear_combination (-(source i + u * direction i k)) * h1

def cr_rot (j : Fin 4) (u v : ℂ) : cr (source j * u) (source j * v) = cr u v := by
  have h : (source j).re * (source j).re + (source j).im * (source j).im = 1 := by
    have := Complex.sq_norm (source j); rw [source_norm, Complex.normSq_apply] at this; grind
  simp only [cr, Complex.mul_re, Complex.mul_im]
  linear_combination (u.re * v.im - u.im * v.re) * h

def PT_rot_le {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k : Fin n) : PT j k ⊆ PT (j + j') k := by
  rintro t ⟨h1, i, l, h2, h3⟩
  refine ⟨(IntT_iff hn _ _ _).2 ((IntT_iff hn _ _ _).1 h1), i + j', l, ?_, ?_⟩
  · rw [zf_rot hn]; exact trace_rot hn _ _ _ _ h2
  · rw [dir_rot, dir_rot, cr_rot]; exact h3

def PT_rot {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) : PT j k = PT 0 k := by
  apply Set.Subset.antisymm
  · have := PT_rot_le hn j (-j) k; simpa using this
  · have := PT_rot_le hn 0 j k; simpa using this
end
end OMA.Aux338423
