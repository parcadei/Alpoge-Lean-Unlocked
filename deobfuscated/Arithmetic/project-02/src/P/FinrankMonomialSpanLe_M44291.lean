module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.rational_function_extension_degree_bound
open MvPolynomial

theorem exists_polynomial_quotient_of_mem_adjoin_1 {κ K ι : Type*} [Field κ] [Field K] [Algebra κ K] {i : ι → K} {x : K}
    (hx : x ∈ IntermediateField.adjoin κ (Set.range i)) :
    ∃ r s : MvPolynomial ι κ, aeval i s ≠ 0 ∧ x * aeval i s = aeval i r := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff κ i x).1 hx
  by_cases hs : aeval i s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, div_mul_cancel₀ _ hs⟩

theorem mul_mem_restrict_degree {σ R : Type*} [CommSemiring R] {p q : MvPolynomial σ R} {a b : ℕ}
    (hp : p ∈ restrictDegree σ R a) (hq : q ∈ restrictDegree σ R b) : p * q ∈ restrictDegree σ R (a + b) := by
  classical
  rw [mem_restrictDegree] at hp hq ⊢
  intro s hs i
  obtain ⟨u, hu, v, wed_100, rfl⟩ := Finset.mem_add.1 (support_mul p q hs)
  simpa using Nat.add_le_add (hp u hu i) (hq v wed_100 i)

theorem mem_restrict_degree_of_total_degree_le {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R} {a : ℕ}
    (hp : p.totalDegree ≤ a) : p ∈ restrictDegree σ R a := by
  classical
  rw [mem_restrictDegree]
  intro s hs i
  refine le_trans ?_ ((le_totalDegree hs).trans hp)
  by_cases hi : i ∈ s.support
  · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.1 hi]

section Span
variable (κ : Type*) {K ι ο : Type*} [Field κ] [Field K] [Algebra κ K] [Fintype ι] [DecidableEq ι] [Fintype ο] (t : ι → K)
  (e : ο → K)

def bounded_monomial_span_1 (a : ℕ) : Submodule κ K :=
  Submodule.span κ (Set.range fun q : (ι → Fin (a + 1)) × ο =>
    aeval t (monomial (Finsupp.equivFunOnFinite.symm fun i => (q.1 i : ℕ)) (1 : κ)) * e q.2)

instance (a : ℕ) : Module.Finite κ (bounded_monomial_span_1 κ t e a) := by
  unfold bounded_monomial_span_1
  exact Module.Finite.span_of_finite κ (Set.finite_range _)

theorem finrank_monomial_span_le_1 (a : ℕ) :
    Module.finrank κ (bounded_monomial_span_1 κ t e a) ≤ (a + 1) ^ Fintype.card ι * Fintype.card ο := by
  refine (finrank_range_le_card _).trans ?_
  simp [Fintype.card_fun]

variable {κ t e}

theorem bounded_monomial_span_mono {a b : ℕ} (h : a ≤ b) : bounded_monomial_span_1 κ t e a ≤ bounded_monomial_span_1 κ t e b := by
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨σ, l⟩, rfl⟩
  exact ⟨(fun i => Fin.castLE (by omega) (σ i), l), by simp⟩

theorem mul_mem_bounded_monomial_span_2 {a : ℕ} {p : MvPolynomial ι κ} (hp : p ∈ restrictDegree ι κ a) (l : ο) :
    aeval t p * e l ∈ bounded_monomial_span_1 κ t e a := by
  classical
  rw [mem_restrictDegree] at hp
  rw [p.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun s hs => ?_
  have h1 : monomial s (p.coeff s) = p.coeff s • monomial s (1 : κ) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, smul_mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(fun i => ⟨s i, Nat.lt_succ_of_le (hp s hs i)⟩, l), ?_⟩)
  simp [Finsupp.equivFunOnFinite_symm_coe]

omit [DecidableEq ι] in
theorem monomial_mem_restrict_degree {a : ℕ} (σ : ι → Fin (a + 1)) :
    monomial (Finsupp.equivFunOnFinite.symm fun i => (σ i : ℕ)) (1 : κ) ∈ restrictDegree ι κ a := by
  classical
  rw [mem_restrictDegree]
  intro s hs i
  simp only [support_monomial, one_ne_zero, if_false, Finset.mem_singleton] at hs
  subst hs
  simpa using Fin.is_le (σ i)

theorem aeval_mul_mem_bounded_span {a b : ℕ} {p : MvPolynomial ι κ} (hp : p ∈ restrictDegree ι κ a) {w : K}
    (hw : w ∈ bounded_monomial_span_1 κ t e b) : aeval t p * w ∈ bounded_monomial_span_1 κ t e (a + b) := by
  classical
  unfold bounded_monomial_span_1 at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨σ, l⟩, rfl⟩ := hx
    rw [← mul_assoc, ← map_mul]
    refine mul_mem_bounded_monomial_span_2 (mul_mem_restrict_degree hp ?_) l
    exact monomial_mem_restrict_degree σ
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

end Span

theorem exists_bound_of_trdeg {κ K n : Type} [Field κ] [Field K] [Algebra κ K] [Finite n] (ξ : n → K)
    (hξ : IntermediateField.adjoin κ (Set.range ξ) = ⊤) {d : ℕ} (hd : Algebra.trdeg κ K = d) :
    ∃ C₀ : ℕ, ∀ (N : ℕ) {ι : Type} [Fintype ι] (b : ι → K), LinearIndependent κ b →
      (∀ i, ∃ p : MvPolynomial n κ, p.totalDegree ≤ N ∧ aeval ξ p = b i) → Fintype.card ι ≤ C₀ * (N + 1) ^ d := by
  classical
  haveI : Fintype n := Fintype.ofFinite n
  obtain ⟨ι₀, t, ht⟩ := exists_isTranscendenceBasis' κ K
  obtain ⟨_, h_inj_177⟩ := Cardinal.mk_eq_nat_iff_fintype.1 (ht.cardinalMk_eq_trdeg.trans hd)
  set L₀ := IntermediateField.adjoin κ (Set.range t)
  haveI : Algebra.IsAlgebraic L₀ K := ht.isAlgebraic_field
  have htop : IntermediateField.adjoin L₀ (Set.range ξ) = ⊤ := by
    apply IntermediateField.restrictScalars_injective κ
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, hξ, sup_top_eq, IntermediateField.restrictScalars_top]
  haveI : FiniteDimensional L₀ K := by
    have := IntermediateField.finiteDimensional_adjoin (K := L₀) (S := Set.range ξ)
      fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    rw [htop] at this
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  set m := Module.finrank L₀ K
  let bs := Module.finBasis L₀ K
  let e : Option (Fin m) → K := fun o => o.elim 1 fun i => bs i
  choose r s hs hrs using fun q : n × Option (Fin m) × Fin m =>
    exists_polynomial_quotient_of_mem_adjoin_1 (κ := κ) (i := t) (bs.repr (ξ q.1 * e q.2.1) q.2.2).2
  set H := ∏ q, s q
  have hH : aeval t H ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun q _ => hs q
  let A : n × Option (Fin m) × Fin m → MvPolynomial ι₀ κ := fun q => r q * ∏ q' ∈ Finset.univ.erase q, s q'
  have hA : ∀ j l i, ((bs.repr (ξ j * e l) i : L₀) : K) * aeval t H = aeval t (A (j, l, i)) := by
    intro j l i
    simp only [A, H, map_mul, map_prod, ← hrs (j, l, i), mul_assoc]
    rw [Finset.mul_prod_erase _ (fun q' => aeval t (s q')) (Finset.mem_univ _)]
  set δ := max 1 (max H.totalDegree (Finset.univ.sup fun q => (A q).totalDegree))
  have hδ : 1 ≤ δ := le_max_left _ _
  have h_mem_2050 : H ∈ restrictDegree ι₀ κ δ :=
    mem_restrict_degree_of_total_degree_le ((le_max_left _ _).trans (le_max_right _ _))
  have h_loc_14764 : ∀ q, A q ∈ restrictDegree ι₀ κ δ := fun q => mem_restrict_degree_of_total_degree_le
    ((Finset.le_sup (f := fun q => (A q).totalDegree) (Finset.mem_univ q)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  set W := bounded_monomial_span_1 κ t e
  have bounded_field_representation_one : (1 : K) ∈ W 0 := by
    have := mul_mem_bounded_monomial_span_2 (t := t) (e := e) (κ := κ) (p := 1) (a := 0)
      (mem_restrict_degree_of_total_degree_le (by simp)) none
    simpa [e] using this
  have hh : ∀ {b : ℕ} {w : K}, w ∈ W b → aeval t H * w ∈ W (b + δ) := fun hw => by
    rw [add_comm]; exact aeval_mul_mem_bounded_span h_mem_2050 hw
  have ten_101 : ∀ k : ℕ, ∀ {b : ℕ} {w : K}, w ∈ W b → aeval t H ^ k * w ∈ W (b + k * δ) := by
    intro k
    induction k with
    | zero => intro b w hw; simpa using hw
    | succ k ih => intro b w hw; rw [pow_succ', mul_assoc, add_one_mul, ← add_assoc]; exact hh (ih hw)
  have exists_square_parameter_configuration : ∀ j l, aeval t H * ξ j * e l ∈ W δ := by
    intro j l
    rw [mul_assoc, ← bs.sum_repr (ξ j * e l), Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← mul_assoc, mul_comm (aeval t H), hA j l i]
    exact mul_mem_bounded_monomial_span_2 (h_loc_14764 (j, l, i)) (some i)
  have h_loc_1708 : ∀ j, ∀ {b : ℕ} {w : K}, w ∈ W b → aeval t H * ξ j * w ∈ W (b + δ) := by
    intro j b w hw
    unfold W bounded_monomial_span_1 at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨σ, l⟩, rfl⟩ := hx
      have key := aeval_mul_mem_bounded_span (monomial_mem_restrict_degree (κ := κ) σ) (exists_square_parameter_configuration j l)
      convert key using 1
      ring
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have h_monic_17 : ∀ (s : n →₀ ℕ) (b : ℕ) (w : K), w ∈ W b →
      aeval t H ^ s.degree * aeval ξ (monomial s (1 : κ)) * w ∈ W (b + s.degree * δ) := by
    intro s
    refine Finsupp.induction_linear s ?_ ?_ ?_
    · intro b w hw; simpa using hw
    · intro f g hf hg b w hw
      have := hf _ _ (hg _ _ hw)
      rw [map_add Finsupp.degree, add_mul, ← add_assoc, add_right_comm b]
      convert this using 1
      rw [show monomial (f + g) (1 : κ) = monomial f 1 * monomial g 1 by rw [monomial_mul, one_mul], map_mul,
        pow_add]
      ring
    · intro a k b w hw
      simp only [Finsupp.degree_single, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
      induction k with
      | zero => simpa using hw
      | succ k ih =>
        have := h_loc_1708 a ih
        rw [add_one_mul, ← add_assoc]
        convert this using 1
        ring
  refine ⟨(m + 1) * δ ^ d, fun N ι _ b hb hp => ?_⟩
  choose p h_loc_6042 hpb using hp
  have hmem : ∀ i, aeval t H ^ N * b i ∈ W (N * δ) := by
    intro i
    rw [← hpb i, (p i).as_sum, map_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsN : s.degree ≤ N := by
      have := le_totalDegree hs
      exact this.trans (h_loc_6042 i)
    have h1 : monomial s ((p i).coeff s) = (p i).coeff s • monomial s (1 : κ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have key := ten_101 (N - s.degree) (h_monic_17 s 0 1 bounded_field_representation_one)
    rw [zero_add, ← add_mul, Nat.add_sub_cancel' hsN] at key
    rw [h1, map_smul, mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    convert key using 1
    rw [mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hsN]
  have hinj : Function.Injective (LinearMap.mulLeft κ (aeval t H ^ N)) :=
    mul_right_injective₀ (pow_ne_zero N hH)
  have hli := hb.map' _ (LinearMap.ker_eq_bot.2 hinj)
  have h_linIndep_29 : LinearIndependent κ fun i => (⟨aeval t H ^ N * b i, hmem i⟩ : W (N * δ)) :=
    LinearIndependent.of_comp (W (N * δ)).subtype hli
  have h1 := h_linIndep_29.fintype_card_le_finrank
  have h2 := finrank_monomial_span_le_1 κ t e (N * δ)
  rw [h_inj_177, Fintype.card_option, Fintype.card_fin] at h2
  calc Fintype.card ι ≤ (N * δ + 1) ^ d * (m + 1) := h1.trans h2
    _ ≤ (δ * (N + 1)) ^ d * (m + 1) := by
      have hle : N * δ + 1 ≤ δ * (N + 1) := by rw [mul_add, mul_one, mul_comm δ N]; exact Nat.add_le_add_left hδ _
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle _)
    _ = (m + 1) * δ ^ d * (N + 1) ^ d := by rw [mul_pow, mul_comm, ← mul_assoc]

end Corollaries_1.LogCotangent_1.rational_function_extension_degree_bound
