import P.FiniteRelationWitnesses_M03304
import P.AlgebraicIndependentOfAdjoinEqTop_M38827
import P.SumPullbackEqOfBilinearFormEq_M85187

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.Int_100
open Matrix MvPolynomial finite_scale_index.H finite_scale_index.N finite_scale_index.N.IntermediateFieldIntegrality_2
open Finsupp (degree)

theorem abs_sum_smul_matrix_apply_le {ι : Type} [Fintype ι] {f g : ι → ℤ} {a b m : ℕ} (c : Fintype.card ι ≤ m) (h : ∀ i, |f i| ≤ 2 ^ a)
    (h' : ∀ i, |g i| ≤ 2 ^ b) : |∑ i, f i * g i| ≤ 2 ^ (m + (a + b)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun i _ => ?_).trans ?_)
  · rw [abs_mul, pow_add]
    exact mul_le_mul (h i) (h' i) (abs_nonneg _) (by positivity)
  · rw [nsmul_eq_mul, pow_add _ m]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c.trans Nat.lt_two_pow_self.le) (by positivity)

theorem abs_det_le_pow_two {n a m : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (c : n ≤ m) (h : ∀ i j, |G i j| ≤ 2 ^ a) : |G.det| ≤ 2 ^ ((m + a) * m) := by
  have := det_le (abv := AbsoluteValue.abs) h
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine this.trans (le_trans ?_ (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ c)))
  rw [pow_mul, pow_add, mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast n.factorial_le_pow.trans (Nat.pow_le_pow_left (c.trans Nat.lt_two_pow_self.le) n)) (by positivity)

theorem exists_bounded_integral_solution {I E : Type} [Fintype I] (c : E → I → ℤ) (b : E → ℤ) {u m : ℕ} (hm : Fintype.card I ≤ m)
    (hc : ∀ α, |b α| ≤ 2 ^ u ∧ ∀ i, |c α i| ≤ 2 ^ u) (x : I → ℂ) (hx : ∀ α, ∑ i, c α i * x i = b α) :
    ∃ (Δ : ℕ) (X : I → ℤ), 0 < Δ ∧ Δ ≤ 2 ^ ((2 * m + 2 * u) * (m + 1)) ∧ (∀ i, |X i| ≤ 2 ^ ((2 * m + 2 * u) * (m + 1))) ∧
      ∀ α, ∑ i, c α i * X i = Δ * b α := by
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℚ fun α i => (c α i : ℚ)
  haveI := li.finite
  haveI := Fintype.ofFinite κ
  have n := li.fintype_card_le_finrank.trans ((Module.finrank_pi ℚ).trans_le hm)
  have e := (Fintype.equivFin κ).symm
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix I (Fin (Fintype.card κ)) ℤ, ∀ i k, Y i k = c (a (e k)) i := ⟨of _, fun _ _ => rfl⟩
  have d0 := SiegelGeometry.weighted_degree_sequence_condition.gram_det_ne_zero_of_independent (K := ℚ) Y (by simp only [hY]; exact li.comp e e.injective)
  have mixed_anticommutator_eq_scaled_delta : ∀ i k, |Y i k| ≤ 2 ^ u := fun i k => hY i k ▸ (hc _).2 i
  have g1 : ∀ k l, |(Yᵀ * Y) k l| ≤ 2 ^ (m + (u + u)) := fun k l => abs_sum_smul_matrix_apply_le hm (mixed_anticommutator_eq_scaled_delta · k) (mixed_anticommutator_eq_scaled_delta · l)
  have shifted_commutator_sandwich_eq_zero := mulVec_cramer (Yᵀ * Y) fun k => b (a (e k))
  have map_zeta_ratio_inv_action : ∀ i, |(Y *ᵥ cramer (Yᵀ * Y) fun k => b (a (e k))) i| ≤ _ := fun i => abs_sum_smul_matrix_apply_le (by simpa using n) (mixed_anticommutator_eq_scaled_delta i) fun k =>
    abs_det_le_pow_two (a := m + (u + u)) n fun i j => by
      rw [updateCol_apply]
      split_ifs
      exacts [(hc _).1.trans (pow_le_pow_right₀ one_le_two (by omega)), g1 i j]
  have d1 := abs_det_le_pow_two n g1
  rw [← mulVec_mulVec] at shifted_commutator_sandwich_eq_zero
  generalize Y *ᵥ cramer (Yᵀ * Y) (fun k => b (a (e k))) = X at shifted_commutator_sandwich_eq_zero map_zeta_ratio_inv_action
  generalize (Yᵀ * Y).det = δ at d0 d1 shifted_commutator_sandwich_eq_zero
  have l : ∀ α, Fintype.linearCombination ℚ (fun i => X i - δ * x i) (fun i => (c α i : ℚ)) =
      ((∑ i, c α i * X i - δ * b α : ℤ) : ℂ) := fun α => by
    push_cast
    rw [Fintype.linearCombination_apply, ← hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]; ring
  refine ⟨δ.natAbs, δ.sign • X, Int.natAbs_pos.2 d0, ?_, fun i => ?_, fun α => ?_⟩
  · rw [← Int.natCast_natAbs] at d1
    exact_mod_cast d1.trans (pow_le_pow_right₀ one_le_two (by nlinarith))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_sign_of_ne_zero d0, one_mul]
    exact (map_zeta_ratio_inv_action i).trans (pow_le_pow_right₀ one_le_two (by nlinarith))
  · have := (l α).symm.trans ((Submodule.span_le (p := LinearMap.ker _)).2 (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨k, rfl⟩ := e.surjective k
      refine (l _).trans (Int.cast_eq_zero.2 (sub_eq_zero.2 ?_))
      simp only [← hY]
      exact congrFun shifted_commutator_sandwich_eq_zero k) (s.ge (Submodule.subset_span ⟨α, rfl⟩)))
    rw [← Int.sign_mul_self_eq_natAbs, mul_assoc, ← sub_eq_zero.1 (Int.cast_eq_zero.1 this), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem exists_nondegenerate_fractional_functional (K : Equ_100) [FiniteDimensional ℚ K] : ∃ (T : ℂ →+ ℂ) (c D₀ : ℕ), (∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x) ∧
    (∀ D e ω z, D ≤ 2 ^ e → HeightGrowthBounds K D₀ ω → HeightGrowthBounds K D z → ∃ m : ℤ, (m : ℂ) = (D₀ * D : ℕ) * T (ω * z) ∧ |m| ≤ 2 ^ (c + 2 * e)) ∧
    0 < D₀ ∧ ∀ z ∈ K, (∀ ω, HeightGrowthBounds K D₀ ω → T (ω * z) = 0) → z = 0 := by
  classical
  choose τ hτ using fun σ : K →ₐ[ℚ] ℂ => (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 K.toSubfield lie_102).1 σ.toRingHom
  have B := Module.finBasis ℚ K
  obtain ⟨D₀, d0, hD⟩ := exists_uniform_height_bound (k := K) (Finset.univ.image fun i => (B i : ℂ)) (by simp)
  obtain ⟨T, hT⟩ : ∃ T : ℂ →+ ℂ, ∀ z, T z = ∑ σ, τ σ z := ⟨∑ σ, (τ σ).toAddMonoidHom, fun z => AddMonoidHom.finsetSum_apply _ _ _⟩
  have t1 : ∀ z : K, algebraMap ℚ ℂ (Algebra.trace ℚ K z) = T z := fun z =>
    (trace_eq_sum_embeddings ℂ).trans ((hT z).trans (Finset.sum_congr rfl fun σ _ => hτ σ z)).symm
  have t2 : ∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x := fun x z h => by simp only [hT, map_mul, h, Finset.sum_mul]
  refine ⟨T, Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀, D₀, t2, fun D e ω z l h h' => ?_, d0, fun z m h => ?_⟩
  · have s := h.mul h'
    have s' := (height_growth_of_le (le_refl (D₀ * D))).mul s
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ)
      ((isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective (x := ⟨_, s'.1⟩)).1 s.2.1))
    have e1 : (m : ℂ) = T ((D₀ * D : ℕ) * (ω * z)) := by rw [← t1 ⟨_, s'.1⟩, ← hm]; simp
    refine ⟨m, by rw [e1, mul_comm, t2 _ _ fun τ => map_natCast τ _, mul_comm], ?_⟩
    have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun σ _ => s'.2.2 (τ σ))
    rw [← hT, ← e1, Complex.norm_intCast, nsmul_eq_mul] at this
    have exists_square_decomposition_of_quartic := Nat.mul_le_mul (D₀.lt_two_pow_self).le l
    have exi_119 : Fintype.card (K →ₐ[ℚ] ℂ) * (D₀ * D * (D₀ * D)) ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) :=
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul exists_square_decomposition_of_quartic exists_square_decomposition_of_quartic)).trans_eq (by ring)
    rw [Finset.card_univ] at this
    have exists_affine_fourth_power_repr : |(m : ℝ)| ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) := this.trans (by exact_mod_cast exi_119)
    exact_mod_cast exists_affine_fourth_power_repr
  · have k : ∀ i, Algebra.traceForm ℚ K ⟨z, m⟩ (B i) = (0 : K →ₗ[ℚ] ℚ) (B i) := fun i => by
      rw [Algebra.traceForm_apply, LinearMap.zero_apply, ← map_eq_zero (algebraMap ℚ ℂ), t1, mul_comm]
      exact h _ (hD _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact congrArg Subtype.val ((traceForm_nondegenerate ℚ K).1 ⟨z, m⟩ fun y =>
      (LinearMap.congr_fun (B.ext k) y).trans (LinearMap.zero_apply y))

theorem small (K : Equ_100) [FiniteDimensional ℚ K] : ∃ c₀ : ℕ, ∀ (ι E : Type) (s : Finset ι) (c : E → ι → ℂ) (b : E → ℂ) (D e m v : ℕ)
    (x : ι → ℂ), 0 < D → D ≤ 2 ^ e → s.card ≤ m → v = (2 * m + 2 * (c₀ + 2 * e)) * (m + 1) →
    (∀ α, HeightGrowthBounds K D (b α) ∧ ∀ i ∈ s, HeightGrowthBounds K D (c α i)) → (∀ i (τ : ℂ ≃+* ℂ), τ (x i) = x i) → (∀ α, b α + ∑ i ∈ s, x i * c α i = 0) →
    ∃ (Δ : ℕ) (X : ι → ℤ), 0 < Δ ∧ Δ ≤ 2 ^ v ∧ (∀ i ∈ s, |X i| ≤ 2 ^ v) ∧ ∀ α, Δ * b α + ∑ i ∈ s, X i * c α i = 0 := by
  obtain ⟨T, c₀, D₀, t1, t2, d0, matrix_submodule_bound_combined⟩ := exists_nondegenerate_fractional_functional K
  refine ⟨c₀, fun ι E s c b D e m v x p l hm wed_100 h hx hs => ?_⟩
  choose b' evr_100 blm_100 using fun a : E × {ω // HeightGrowthBounds K D₀ ω} => t2 D e _ _ l a.2.2 (h a.1).1.exi_106
  choose c' c1 c2 using fun (a : E × {ω // HeightGrowthBounds K D₀ ω}) (i : s) => t2 D e _ _ l a.2.2 ((h a.1).2 i i.2)
  have k : ∀ (y : ι → ℂ) (δ : ℂ), (∀ i (τ : ℂ ≃+* ℂ), τ (y i) = y i) → (∀ τ : ℂ ≃+* ℂ, τ δ = δ) → ∀ a,
      ∑ i : s, c' a i * y i - δ * b' a = (D₀ * D : ℕ) * T (a.2 * (δ * b a.1 + ∑ i ∈ s, y i * c a.1 i)) := fun y δ h1 h2 a => by
    rw [evr_100, mul_neg, map_neg, mul_add, map_add, mul_comm δ (b _), ← mul_assoc a.2.1, t1 _ _ h2, Finset.mul_sum, map_sum, mul_add,
      Finset.mul_sum, ← Finset.sum_coe_sort s, Finset.sum_congr rfl fun i _ => show c' a i * y i =
        (D₀ * D : ℕ) * T (a.2 * (y i * c a.1 i)) by rw [c1, mul_comm (y i), ← mul_assoc a.2.1, t1 _ _ (h1 i), mul_assoc]]
    ring
  obtain ⟨Δ, X, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := exists_bounded_integral_solution c' b' (by simpa using hm) (fun a => ⟨blm_100 a, c2 a⟩) (fun i => x i) fun a => by
    have := k x 1 hx (fun τ => map_one τ) a
    rwa [one_mul, one_mul, hs, mul_zero, map_zero, mul_zero, sub_eq_zero] at this
  obtain ⟨X', hX⟩ : ∃ X' : ι → ℤ, ∀ i : s, X' i = X i := ⟨_, Subtype.val_injective.extend_apply X 0⟩
  refine ⟨Δ, X', x1, by rw [wed_100]; exact deformed_anticommutator, fun i m => by rw [wed_100, hX ⟨i, m⟩]; exact cubic_parameter_bound _,
    fun α => matrix_submodule_bound_combined _ (add_mem (mul_mem (natCast_mem K _) (h α).1.1)
    (sum_mem fun i m => mul_mem (intCast_mem K _) ((h α).2 i m).1)) fun ω o => ?_⟩
  have := k (fun i => X' i) Δ (fun i τ => map_intCast τ _) (fun τ => map_natCast τ _) (α, ⟨ω, o⟩)
  simp only [hX] at this
  rw [sub_eq_zero.2 (by exact_mod_cast delta_le_initial_mul_pow_two _)] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 (Nat.mul_pos d0 p).ne')

variable {S S' : Type} [CommRing S] [CommRing S'] {r j D D' : ℕ} {p q : Polynomial (MvPolynomial (Fin r) S)}
def integral_matrix_coefficient_bound (j D : ℕ) (p : Polynomial (MvPolynomial (Fin r) S)) : Prop :=
  p.Monic ∧ p.natDegree = D ∧ ∀ e, (p.coeff e).IsHomogeneous (j * (D - e))
theorem integral_matrix_coefficient_bound.eval_weighted_scaling (h : integral_matrix_coefficient_bound j D p) : coefficient_condition_2 j p := fun e => by rw [h.2.1]; exact h.2.2 e
theorem integral_matrix_coefficient_bound.map [Nontrivial S'] (h : integral_matrix_coefficient_bound j D p) (g : S →+* S') : integral_matrix_coefficient_bound j D (p.map (MvPolynomial.map g)) :=
  ⟨h.1.map _, (h.1.natDegree_map _).trans h.2.1, fun e => by rw [Polynomial.coeff_map]; exact (h.2.2 e).map g⟩
theorem integral_matrix_coefficient_bound.mul (h : integral_matrix_coefficient_bound j D p) (h' : integral_matrix_coefficient_bound j D' q) : integral_matrix_coefficient_bound j (D + D') (p * q) := by
  refine ⟨h.1.mul h'.1, by rw [h.1.natDegree_mul h'.1, h.2.1, h'.2.1], fun e => ?_⟩
  rw [Polynomial.coeff_mul]
  refine .sum _ _ _ fun x m => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 m
  by_cases a : D < x.1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.2.1.trans_lt a), zero_mul]; exact isHomogeneous_zero _ _ _
  by_cases b : D' < x.2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h'.2.1.trans_lt b), mul_zero]; exact isHomogeneous_zero _ _ _
  rw [show D + D' - e = D - x.1 + (D' - x.2) by omega, mul_add]
  exact (h.2.2 _).mul (h'.2.2 _)
theorem coefficient_is_homogeneous (e : ℕ) : ((Polynomial.X ^ D : Polynomial (MvPolynomial (Fin r) S)).coeff e).IsHomogeneous (j * (D - e)) := by
  rw [Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [h, Nat.sub_self]; exact isHomogeneous_one _ _
  · exact isHomogeneous_zero _ _ _
theorem matrix_degree_finset_prod {ι : Type} (s : Finset ι) {f : ι → Polynomial (MvPolynomial (Fin r) S)} (h : ∀ i, integral_matrix_coefficient_bound j D (f i)) :
    integral_matrix_coefficient_bound j (s.card * D) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Polynomial.monic_one, by simp, fun e => by simpa using coefficient_is_homogeneous (S := S) (r := r) (j := j) (D := 0) e⟩
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (f i), Nat.succ_mul]; exact ih.mul (h i)

variable (r j D) in
def reindex_sigma_of_admissible : Finset (ℕ × (Fin r →₀ ℕ)) := (Finset.range D ×ˢ uniform_arithmetic_bounds r (j * D)).filter fun i => degree i.2 = j * (D - i.1)
theorem mem_reindexed_sigma_iff {i : ℕ × (Fin r →₀ ℕ)} : i ∈ reindex_sigma_of_admissible r j D ↔ i.1 < D ∧ degree i.2 = j * (D - i.1) := by
  rw [reindex_sigma_of_admissible, Finset.mem_filter, Finset.mem_product, Finset.mem_range, transfer_mem_product_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩, h.2⟩⟩
theorem card_relation_witnesses : (reindex_sigma_of_admissible r j D).card ≤ D * (j * D + 1) ^ r :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, Finset.card_range]; exact Nat.mul_le_mul_left _ card_le_valuation_sublevel_card)
variable (j D) in
def lo (x : ℕ × (Fin r →₀ ℕ) → S) : Polynomial (MvPolynomial (Fin r) S) :=
  ∑ i ∈ reindex_sigma_of_admissible r j D, Polynomial.monomial i.1 (monomial i.2 (x i))
theorem truncated_series_coeff_coeff (x : ℕ × (Fin r →₀ ℕ) → S) (e ν) :
    ((lo j D x).coeff e).coeff ν = if (e, ν) ∈ reindex_sigma_of_admissible r j D then x (e, ν) else 0 := by
  rw [lo, Polynomial.finsetSum_coeff, coeff_sum, ← Finset.sum_ite_eq' _ (e, ν) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a : i.1 = e <;> by_cases b : i.2 = ν <;> simp [Polynomial.coeff_monomial, coeff_monomial, Prod.ext_iff, a, b]
theorem truncated_series_coeff_eq_zero (x : ℕ × (Fin r →₀ ℕ) → S) (e : ℕ) (h : D ≤ e) : (lo j D x).coeff e = 0 :=
  MvPolynomial.ext _ _ fun ν => (truncated_series_coeff_coeff x e ν).trans (if_neg fun m => (mem_reindexed_sigma_iff.1 m).1.not_ge h)
theorem monic_polynomial_matrix_condition [Nontrivial S] (x : ℕ × (Fin r →₀ ℕ) → S) : integral_matrix_coefficient_bound j D (Polynomial.X ^ D + lo j D x) := by
  have d := (Polynomial.degree_lt_iff_coeff_zero _ _).2 (truncated_series_coeff_eq_zero (j := j) (D := D) x)
  refine ⟨Polynomial.monic_X_pow_add d, (Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rwa [Polynomial.degree_X_pow])).trans (Polynomial.natDegree_X_pow D), fun e => ?_⟩
  rw [Polynomial.coeff_add]
  exact (coefficient_is_homogeneous e).add fun ν h => (DFunLike.congr_fun Finsupp.degree_eq_weight_one ν).symm.trans
    (mem_reindexed_sigma_iff.1 (not_not.1 fun m : ¬ (e, ν) ∈ _ => h ((truncated_series_coeff_coeff x e ν).trans (if_neg m)))).2
theorem integral_matrix_coefficient_bound.eq (h : integral_matrix_coefficient_bound j D p) : p = Polynomial.X ^ D + lo j D fun i => (p.coeff i.1).coeff i.2 := Polynomial.ext fun e => by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  rcases lt_trichotomy e D with l | rfl | l
  · rw [if_neg l.ne, zero_add]
    refine MvPolynomial.ext _ _ fun ν => ?_
    rw [truncated_series_coeff_coeff]
    split_ifs with m
    exacts [rfl, (h.2.2 e).coeff_eq_zero fun c => m (mem_reindexed_sigma_iff.2 ⟨l, c⟩)]
  · rw [if_pos rfl, truncated_series_coeff_eq_zero _ _ le_rfl, add_zero]
    exact (congrArg p.coeff h.2.1.symm).trans h.1.coeff_natDegree
  · rw [if_neg l.ne', truncated_series_coeff_eq_zero _ _ l.le, add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (h.2.1.trans_lt l)]

end finite_scale_index.weight_submonoid.Int_100
