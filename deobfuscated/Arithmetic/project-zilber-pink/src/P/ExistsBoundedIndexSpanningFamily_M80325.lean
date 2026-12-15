import P.IsAlgebraicOfMemAdjoin_M52457

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valued_number_field_extension_property.X
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra finite_scale_index.L finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv Gal_100 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)

variable {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} (ρ : ArithmeticProjectorData D 𝔱) {p d M : ℕ} {v : PadicComplexValuation p} {β δ η : transform_compatible D.n ℚ}
theorem ad_mul_vec_commutes_with_cast (x : complex_coordinate_condition D.n ℂ) : ρ.ω.map Int.cast * ad D.L ℂ x = ad D.L ℂ x * ρ.ω.map Int.cast := by
  simp only [ad, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (Int.castRingHom ℂ).mapMatrix (ρ.exists_common_valuation_denominator.2.1 (Pi.single j 1))
  rw [map_mul, map_mul, show ad D.L ℤ (Pi.single j 1) = D.L.c j by ext; simp [ad, Pi.single_apply]] at this
  exact this
theorem pow_mul_vec_of_eigenvector {A : transform_compatible D.n ℂ} {x : complex_coordinate_condition D.n ℂ} {l : ℂ} (h : A *ᵥ x = l • x) (m : ℕ) : (A ^ m) *ᵥ x = l ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
theorem all {ι : Type} (e : Module.Basis ι ℂ (complex_coordinate_condition D.n ℂ)) (A : transform_compatible D.n ℂ) (W : Submodule ℂ (complex_coordinate_condition D.n ℂ)) (h : ∀ j, A *ᵥ e j ∈ W) (z) :
    A *ᵥ z ∈ W := (Submodule.span_le (p := W.comap A.mulVecLin)).2 (Set.range_subset_iff.2 h) (e.mem_span z)
theorem block_map_intertwines (α : transform_compatible D.n ℚ) (x) : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (α *ᵥ x)) = intermediate_field_of_polynomial_hypotheses α *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) := (congrArg block_mem_lie_algebra_iff (lifted_matrix_mul_vec α x)).symm.trans (coordinates_action α _)
theorem complexification_real_smul (t : ℚ) (x : transform_compatible D.n ℚ) : intermediate_field_of_polynomial_hypotheses (t • x) = (t : ℂ) • intermediate_field_of_polynomial_hypotheses x := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem exi_200 {f : Fin 3 → ℂ} (h : f 1 = 1) (h' : f 0 * f 2 = 1) {a b} (n : a ≠ b) (e : f a = f b) (c) : f c ^ 2 = 1 := by
  have : f 0 = f 2 := by fin_cases a <;> fin_cases b <;> simp_all [eq_comm (a := (1 : ℂ))]
  fin_cases c <;> simp_all [pow_two]
theorem scaled_row_array_mem (hp : p.Prime) (c : d.Coprime p) (h : WeightedPullbackData D D (d * p) β) : LabelledRowArray v.V.toSubring ((p : ℂ) • intermediate_field_of_polynomial_hypotheses β) := by
  have := (scaled_pullback_row_array h).smul (coprime_inv_mem (v := v) hp c).2
  rwa [Nat.cast_mul, mul_smul, inv_smul_smul₀ (coprime_inv_mem (v := v) hp c).1] at this
theorem exists_paired_eigenvalues (hk : WeightedPullbackData D D d δ) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : ∃ x : _ → ℂ, (∀ j, intermediate_field_of_polynomial_hypotheses δ *ᵥ ρ.e j = x j • ρ.e j) ∧
    ∀ τ, x (τ, 1) = 1 ∧ x (τ, 0) * x (τ, 2) = 1 := by
  have o : ∀ τ, intermediate_field_of_polynomial_hypotheses δ *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun τ => (Submodule.span_le (p := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (block_map_intertwines δ a).symm.trans (by rw [f a m]; rfl)) (ρ.tor τ)
  choose x hx using InvariantTensorStabilizer.exists_eigenvalue_of_fixes_basis ρ.wt (height_coordinates_eq_mul_vec hk) o
  refine ⟨x, hx, fun τ => ⟨smul_left_injective ℂ (ρ.e.ne_zero _) (((hx _).symm.trans (o τ)).trans (one_smul _ _).symm), ?_⟩⟩
  obtain ⟨⟨s, c⟩, n⟩ : ∃ b, ρ.e (τ, 0) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ρ.e b ≠ 0 := by_contra fun z => ρ.e.ne_zero (τ, 0)
    (eq_zero_of_vecMul_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun y => by
      rw [← dotProduct_mulVec, ← ρ.e.sum_repr y]; simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
        fun b => not_not.1 (not_exists.1 z b), smul_zero, Finset.sum_const_zero]))
  have k := ad_skew_adjoint (L := D.L) (ρ.e (τ, 1)) (ρ.e (τ, 0)) (ρ.e (s, c))
  rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul] at k
  have k := mul_right_cancel₀ n k
  obtain ⟨rfl, rfl⟩ : τ = s ∧ c = 2 := by
    by_cases e : τ = s
    · refine ⟨e, Fin.ext (Nat.cast_injective (R := ℂ) ?_)⟩
      rw [ite_eq_left rfl, ite_eq_left e] at k
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_two, Nat.cast_ofNat] at k ⊢
      linear_combination -k
    · simp [e] at k
  have := congrArg (fun X => ρ.e (τ, 0) ⬝ᵥ X *ᵥ ρ.e (τ, 2)) ((height_coordinates_eq_mul_vec hk).scaled_mul_mem_filtration (pullback_factor_mul_inv hk))
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec, vecMul_transpose, hx, hx, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact mul_right_cancel₀ n (this.trans (one_mul _).symm)
theorem valuation_coordinate_formula {σ} {x : _ → ℂ} (h : Gal_100 v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, intermediate_field_of_polynomial_hypotheses δ *ᵥ ρ.e j = x j • ρ.e j) (j) :
    v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) :=
  h.2.2.2 _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (e j)
theorem eigenvalue_pow_ne_one {σ} {x : _ → ℂ} (h : Gal_100 v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, intermediate_field_of_polynomial_hypotheses δ *ᵥ ρ.e j = x j • ρ.e j) {N : ℕ} (o : 0 < N)
    {c : Fin 3} (n : c ≠ 1) : x (σ, c) ^ N ≠ 1 := fun z => by
  have := congrArg v.V.valuation z
  rw [map_pow, map_one, pow_eq_one_iff_of_nonneg zero_le o.ne', valuation_coordinate_formula ρ h e, ite_eq_left rfl, zpow_eq_one_iff_right₀ zero_le v.lt.ne] at this
  exact n (Fin.ext (by simp only [Fin.val_one] at this ⊢; omega))
theorem scaled_denominators_of_embedding (σ) : has_scaled_derivative_denominators 𝔱 (ρ.e (σ, 1)) := ⟨Submodule.span_mono (by rintro _ ⟨a, m, rfl⟩; exact ⟨_, rational_cast_mem_real_span m, rfl⟩) (ρ.tor σ), fun x l n e =>
  by_contra fun z => n (ρ.e.repr.injective (Finsupp.ext fun j => (InvariantTensorStabilizer.repr_eq_zero_of_eigenvalue_ne ρ.e (ρ.wt σ) e fun q => z
    ⟨if σ = j.1 then 1 - (j.2.1 : ℤ) else 0, q.symm.trans (by split_ifs <;> simp)⟩).trans (by simp)))⟩
theorem not_all_one_on_fiber (inu_100 : D.ultrafilter_bounded ⊤ D.y₀) {ι : Type} (g : ι → transform_compatible D.n ℚ) (x : ι → _ → ℂ) (e : ∀ i j, intermediate_field_of_polynomial_hypotheses (g i) *ᵥ ρ.e j = x i j • ρ.e j)
    (n : ∀ j, ∃ i, ∀ c, c ≠ 1 → x i (ρ.J j, c) ≠ 1) (τ) (h : ∀ i c, x i (τ, c) = 1) : False := by
  let Ω : transform_compatible D.n ℂ := ρ.ω.map Int.cast - ρ.a τ • 1
  have eΩ : ∀ j, Ω *ᵥ ρ.e j = (ρ.a j.1 - ρ.a τ) • ρ.e j := fun j => by
    rw [sub_mulVec, ρ.exists_common_valuation_denominator.2.2, smul_mulVec, one_mulVec, sub_smul]
  have e' : ∀ i j, (intermediate_field_of_polynomial_hypotheses (g i) - 1) *ᵥ ρ.e j = (x i j - 1) • ρ.e j := fun i j => by rw [sub_mulVec, e, one_mulVec, sub_smul, one_smul]
  let R := LinearMap.range Ω.mulVecLin
  let U : RootCorootAxioms D.n := (R.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
  have c : ∀ y : complex_coordinate_condition D.n ℚ, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y) = Rat.castHom ℂ ∘ y := fun y => funext fun _ => Complex.ofReal_ratCast _
  have u : ∀ y, y ∈ U ↔ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y) ∈ R := fun y => c y ▸ Iff.rfl
  have b : ∀ j, Pi.basisFun ℂ _ j = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (Pi.single j 1 : complex_coordinate_condition D.n ℚ)) := fun j => funext fun a => by
    simp [c, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  have s : ∀ i z, (intermediate_field_of_polynomial_hypotheses (g i) - 1) *ᵥ z ∈ exists_uniform_bound_of_small_sq_integral U := fun i => all (Pi.basisFun ℂ _) _ _ fun j => by
    have q : intermediate_field_of_polynomial_hypotheses (g i - 1) = intermediate_field_of_polynomial_hypotheses (g i) - 1 := (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (congrArg _ transform_single_one)
    rw [b, ← q, ← block_map_intertwines]
    refine Submodule.subset_span ⟨_, (u _).2 ?_, rfl⟩
    rw [block_map_intertwines, q]
    refine all ρ.e _ _ (fun ⟨σ, a⟩ => ?_) _
    rw [e']
    by_cases o : σ = τ
    · rw [o, h, sub_self, zero_smul]; exact zero_mem _
    · exact R.smul_mem _ ((R.smul_mem_iff (sub_ne_zero.2 (ρ.exists_common_valuation_denominator.1.ne o))).1 ⟨_, eΩ (σ, a)⟩)
  have t := inu_100.2 U (fun y _ y' m => (u _).2 (by
    obtain ⟨z, f⟩ := (u _).1 m
    refine ⟨ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y)) *ᵥ z, ?_⟩
    rw [block_map_intertwines, ← f, show intermediate_field_of_polynomial_hypotheses (ad D.L ℚ y) = _ from map_matrix_ad (Rat.castHom ℂ) y, ← c, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, sub_mul, mul_sub, ad_mul_vec_commutes_with_cast, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])) (by
    rintro _ ⟨-, z, rfl⟩
    have := all ρ.e (ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff D.y₀)) (exists_uniform_bound_of_small_sq_integral U) (fun ⟨σ, a⟩ => by
      rw [ρ.finite_criterion_of_specialization, ad_sum_1, sum_mulVec]
      refine sum_mem fun j _ => ?_
      rw [ρ.wt]
      split_ifs with o
      · obtain ⟨i, n⟩ := n j
        obtain rfl : ρ.J j = σ := o
        by_cases q : a = 1
        · simp [q]
        · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (n a q))).1 (e' i _ ▸ s i _))
      · simp) (block_mem_lie_algebra_iff z)
    rw [ad_smul_of_comm_ring, smul_mulVec, Submodule.smul_mem_iff _ Complex.I_ne_zero, ad_complexification, ← complexify_mul_vec_1] at this
    exact mem_real_span_of_rational_duals.2 fun φ => mem_cell_iff_scaled_bounds.1 this (φ ∘ₗ Complex.reLm.restrictScalars ℚ))
  obtain ⟨z, f⟩ := all (Pi.basisFun ℂ _) 1 R (fun j => by rw [one_mulVec, b]; exact (u _).1 (t trivial)) (ρ.e (τ, 0))
  simpa [show Ω *ᵥ z = _ from f] using InvariantTensorStabilizer.isolate_weight_component ρ.e eΩ z (τ, 0)
theorem exists_finite_fixed_set {S : Set (transform_compatible D.n ℚ)} (sp : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ S) {A : transform_compatible D.n ℂ} {h : complex_coordinate_condition D.n ℂ}
    (f : ∀ s ∈ S, A *ᵥ intermediate_field_of_polynomial_hypotheses s *ᵥ h = intermediate_field_of_polynomial_hypotheses s *ᵥ h) (x : complex_coordinate_condition D.n ℂ) : A *ᵥ ad D.L ℂ x *ᵥ h = ad D.L ℂ x *ᵥ h := by
  have k : ∀ s ∈ Submodule.span ℚ S, A *ᵥ intermediate_field_of_polynomial_hypotheses s *ᵥ h = intermediate_field_of_polynomial_hypotheses s *ᵥ h := fun s m => by
    induction m using Submodule.span_induction with
    | mem x m => exact f x m
    | zero => simp
    | add x y _ _ a b => rw [show intermediate_field_of_polynomial_hypotheses (x + y) = intermediate_field_of_polynomial_hypotheses x + intermediate_field_of_polynomial_hypotheses y from map_add (Rat.castHom ℂ).mapMatrix x y, add_mulVec, mulVec_add, a, b]
    | smul t x _ a => rw [complexification_real_smul, smul_mulVec, mulVec_smul, a]
  simp only [ad, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← integral_matrix_cast_eq, show pairing_condition_of_abs_det_le (D.L.c j) = ad D.L ℚ (Pi.single j 1) by simp [ad, Pi.single_apply]]
  exact k _ (sp _)
theorem mat_100 (hp : p.Prime) (c : M.Coprime p) {r : ℕ} (hr : r.Prime) (b : WeightedPullbackData D D p β) (h : bounded_hypersurface_transform D r M η)
    (m : LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses (β * η * β⁻¹))) : bounded_hypersurface_transform D r M (β * η * β⁻¹) := by
  obtain ⟨⟨j, h⟩, k, A, e⟩ := h
  obtain ⟨-, evr_100, -, -, ⟨B, blm_100⟩, B', def_100⟩ := weighted_pullback_self_iff.1 b
  obtain ⟨M0, Mi⟩ := coprime_inv_mem (v := v) hp c
  have FreeGradedGenerators : (M : ℚ) ≠ 0 := by exact_mod_cast M0
  obtain ⟨Z, z⟩ := integral_of_prime_tests (v := v) hp (α := (M : ℚ)⁻¹ • (r : ℚ) ^ k • (β * η * β⁻¹ - 1)) (fun x y => by
    simpa [one_apply, apply_ite (Rat.cast : ℚ → ℂ)] using ((m.fg_adjoin_and_is_transcendence_basis .tendsto_of_flat_valuation_transfer).smul (pow_mem (natCast_mem _ r) k)).smul Mi x y) 2 ⟨B * A * B', by
      rw [coordinate_map_mul_vec, coordinate_map_mul_vec, blm_100, def_100, (eq_inv_smul_iff₀ FreeGradedGenerators).2 e.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, evr_100]
      module⟩
  have q : Eqv r M (β * η * β⁻¹) 1 := ⟨k, Z, by rw [z, smul_inv_smul₀ FreeGradedGenerators]⟩
  obtain ⟨_, _, a⟩ := exists_prime_power_clearing_denominators (det_bound_one ▸ q : Eqv r M _ (pairing_condition_of_abs_det_le 1))
  exact ⟨exists_weighted_pullback_of_prime_power hr (weighted_pullback_comp (weighted_pullback_comp b h) (exists_left_inverse_pullback b)) a, q⟩
def rectangular_matrix_condition (v : PadicComplexValuation p) (σ : Fin ρ.r) (β : transform_compatible D.n ℚ) : Prop := (∃ d : ℕ, d.Coprime p ∧ WeightedPullbackData D D (d * p) β) ∧
  LabelledRowArray v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * intermediate_field_of_polynomial_hypotheses β) ∧ ¬ LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses β)
variable (k : (scaled_mul_mem_filtration D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem det_pairing_change_frame (h : WeightedPullbackData D D d β) (m : LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses β)) : LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses β⁻¹) :=
  dot_product_ad_eq k (weighted_pullback_transpose h ▸ LabelledRowArray.mul (fun i j => m j i) labelled_rows_of_lie_transform)
theorem labelled_rows_of_lift (h : WeightedPullbackData D D d β) (m : ∀ i, LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses β⁻¹ * intermediate_field_of_polynomial_hypotheses (ad D.L ℚ (Pi.single i 1)) * intermediate_field_of_polynomial_hypotheses β)) : LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses β) := by
  refine pullback_inv_inv h ▸ det_pairing_change_frame k (exists_left_inverse_pullback h) (dot_product_ad_eq k fun i j => ?_)
  have e := m j
  rw [show intermediate_field_of_polynomial_hypotheses (ad D.L ℚ _) = _ from map_matrix_ad (Rat.castHom ℂ) _, ← (height_coordinates_eq_mul_vec (exists_left_inverse_pullback h)).adjoint_matrix_eq (pullback_inverse_mul h),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (scaled_mul_mem_filtration D.L ℂ * intermediate_field_of_polynomial_hypotheses β⁻¹) i j = Pi.single i 1 ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ intermediate_field_of_polynomial_hypotheses β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], dot_killing_mul_vec_eq_trace_2]
  refine sum_mem fun y _ => (LabelledRowArray.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
open IsLocalRing in
theorem lie_102 (norm_lt_one_of_trace_bounds : conjugate_period_lattice_of_rank_one_tests) (curve_point_vanishing_of_fiber_hypotheses : intermediate_field_lifting_condition_1) {E E' : transform_compatible D.n ℂ} {t : Fin D.n ≃ Fin ρ.r × Fin 3} (i : E' * E = 1)
    (h_loc_4884 : ρ.ω.map Int.cast = E * diagonal ((fun j => ρ.a j.1) ∘ t) * E') (a : LabelledRowArray v.V.toSubring E) (a' : LabelledRowArray v.V.toSubring E')
    (u : ∀ σ τ, (ρ.a σ - ρ.a τ)⁻¹ ∈ v.V) (hp : p.Prime) (p2 : p ≠ 2) (σ) : ∃ (S : Finset (complex_coordinate_condition D.n (ZMod p))) (ConvexCoordinateChart : transform_compatible D.n ℚ → _ → Prop),
      S.card ≤ p + 1 ∧ (∀ β, rectangular_matrix_condition ρ v σ β → ∃ s ∈ S, ConvexCoordinateChart β s) ∧ ∀ β β' s, ConvexCoordinateChart β s → ConvexCoordinateChart β' s → LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses (β⁻¹ * β')) := by
  classical
  have am : ∀ σ, ρ.a σ ∈ v.V := fun σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (row_array_diagonal_iff i a a').1 (h_loc_4884 ▸ integral_matrix_cast_eq ρ.ω ▸ labelled_rows_of_integral_transform ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have l := v.lt
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using cont_diff_at_smul_fderiv_apply m h
  have := Fact.mk hp
  have := exists_galois_equivariant_injection (v := v) hp
  let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
  let a₀ := fun τ => (⟨_, am τ⟩ : v.V)
  let E₀ : transform_compatible D.n v.V := of fun x y => ⟨_, a x y⟩
  let E₁ : transform_compatible D.n v.V := of fun x y => ⟨_, a' x y⟩
  have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
  have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
  have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_loc_4884.trans (by
    simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
  have mul_ad_eq_zero_of_weights : ∀ (R : Type) [CommRing R], (scaled_mul_mem_filtration D.L R).det = (scaled_mul_mem_filtration D.L ℤ).det := fun R _ => (Int.cast_det _).symm
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := diagonalization_cardinality_estimate ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
    (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
    ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
      have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
        nu (sub_ne_zero.2 (ρ.exists_common_valuation_denominator.1.ne n)) (u _ _) ((submodule_bound_of_compatible_valuations (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
      exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
    (transpose_action_intertwines ρ _) (fun z => nu (killing_det_ne_zero D.mem) k (by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_ad_eq_zero_of_weights _).symm.trans z)
      rw [mul_ad_eq_zero_of_weights, e, Int.cast_mul, Int.cast_natCast]; exact cont_diff_at_smul_fderiv_apply (intCast_mem _ m) l))
  obtain ⟨ln, S, s1, s2⟩ := curve_point_vanishing_of_fiber_hypotheses _ p _ W p2 scaled_mul_mem_filtration_transpose tez_100 twm_100
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have triple_iterate_le_of_ack_bound : ∀ {B B' : transform_compatible D.n ℤ} {β β'} {d d' : ℕ}, pairing_condition_of_abs_det_le B = ((d * p : ℕ) : ℚ) • β → pairing_condition_of_abs_det_le B' = ((d' * p : ℕ) : ℚ) • β' →
      pairing_condition_of_abs_det_le (Bᵀ * scaled_mul_mem_filtration D.L ℤ * B') = (p ^ 2 : ℚ) • ((d * d' : ℕ) : ℚ) • (βᵀ * scaled_mul_mem_filtration D.L ℚ * β') := fun {B B' β β' d d'} e e' => by
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, show pairing_condition_of_abs_det_le Bᵀ = (pairing_condition_of_abs_det_le B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, smul_smul]
    exact congrArg₂ _ (by push_cast; ring) rfl
  refine ⟨S, fun β s => ∃ d : ℕ, d.Coprime p ∧ WeightedPullbackData D D (d * p) β ∧ ∃ B, pairing_condition_of_abs_det_le B = ((d * p : ℕ) : ℚ) • β ∧ ConjugatePeriodLattice (p ^ 2) (Bᵀ * scaled_mul_mem_filtration D.L ℤ * B) 0 ∧
    ∃ u : complex_coordinate_condition D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u, s1, fun β ⟨⟨d, co, b⟩, e, n⟩ => ?_, ?_⟩
  · obtain ⟨-, evr_100, blm_100, -, ⟨B, eB⟩, -⟩ := weighted_pullback_self_iff.1 b
    have o : Bᵀ * scaled_mul_mem_filtration D.L ℤ * B = (p : ℤ) ^ 2 • (d * d : ℤ) • scaled_mul_mem_filtration D.L ℤ := representation_ext (by
      rw [triple_iterate_le_of_ack_bound eB eB, L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration blm_100.1 evr_100, matrix_cast_smul, matrix_cast_smul]; push_cast; rfl)
    let x := fun j i => (B i j : ZMod p)
    have x0 : ∀ j j', x j ⬝ᵥ scaled_mul_mem_filtration D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
      simpa [mul_apply, mulVec, dotProduct, scaled_mul_mem_filtration, x, -zsmul_eq_mul] using
        congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
    have assemble_modular_levels : B.map Int.cast = (p : ℂ) • (d : ℂ) • intermediate_field_of_polynomial_hypotheses β := (integral_matrix_cast_eq B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp [mul_assoc, mul_left_comm])
    have finite_family_1 : ∀ j, x j ∈ W := fun j => analytic_tensor_entry _ (funext fun y => by
      have := (submodule_bound_of_compatible_valuations ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
        have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : transform_compatible D.n ℂ) =
            (p : ℂ) • (d : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * intermediate_field_of_polynomial_hypotheses β : transform_compatible D.n ℂ) := by
          rw [← mul_smul_comm, ← mul_smul_comm, ← assemble_modular_levels, sub_mul, smul_mul_assoc, one_mul]
        simpa [mul_apply, a₀] using congrFun₂ this y j)) (cont_diff_at_smul_fderiv_apply (e.smul (natCast_mem _ d) y j) l))
      simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
    obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
      have := mul_mem (coprime_inv_mem (v := v) hp co).2 (intCast_mem _ m)
      rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * (d * intermediate_field_of_polynomial_hypotheses β y j) by simpa [e] using congrFun₂ assemble_modular_levels y j),
        inv_mul_cancel_left₀ (coprime_inv_mem (v := v) hp co).1] at this
    obtain ⟨s, m, c, e⟩ := s2 _ (finite_family_1 j) (x0 j j) x1
    choose c' e' using fun j' => ln _ (finite_family_1 j) _ (finite_family_1 j') x1 (x0 j j) (x0 j j') (x0 j' j')
    have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨s, m, d, co, b, B, eB, fun y y' => ⟨d * d * scaled_mul_mem_filtration D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
      fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
  rintro β β' s ⟨d, co, h, B, e, b⟩ ⟨d', homogeneous_coeff_of_weighted_homogeneous, -, B', e', b'⟩
  choose Z z using norm_lt_one_of_trace_bounds _ p _ B B' s hp p2 scaled_mul_mem_filtration_transpose (by rintro _ (rfl | rfl); exacts [b, b'])
  have o : pairing_condition_of_abs_det_le (of Z) = ((d * d' : ℕ) : ℚ) • (βᵀ * scaled_mul_mem_filtration D.L ℚ * β') := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
    simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (triple_iterate_le_of_ack_bound e e') x y))
  refine dot_product_ad_eq k ?_
  obtain ⟨d0, d1⟩ := coprime_inv_mem (v := v) hp (co.mul_left homogeneous_coeff_of_weighted_homogeneous)
  have := (labelled_rows_of_integral_transform (S := v.V.toSubring) (of Z)).smul d1
  rwa [o, complexification_real_smul, Rat.cast_natCast, inv_smul_smul₀ d0, matrix_lift_mul_2, matrix_lift_mul_2, show intermediate_field_of_polynomial_hypotheses (scaled_mul_mem_filtration D.L ℚ) = scaled_mul_mem_filtration D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
    show intermediate_field_of_polynomial_hypotheses βᵀ = (intermediate_field_of_polynomial_hypotheses β)ᵀ from rfl, ← weighted_pullback_transpose h, mul_assoc, ← matrix_lift_mul_2] at this

end finite_scale_index.valued_number_field_extension_property.X
