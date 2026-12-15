import P.ExistsCommonCoordinateIndexing_M27992
import P.MemSubfieldOfFixedByAut_M48658

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.IntegralMatrix
open Matrix Finset NumberFieldPrimes ModularMatrix_2 finite_scale_index.L
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)
section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {a y : complex_coordinate_condition n K} {c : ℕ} {i : ℤ}
theorem fixed_or_fixed_iff_ad_eigenvalue : y ∈ wt L a i ↔ ad L K a *ᵥ y = (i : K) • y := Module.End.mem_eigenspace_iff
theorem integral_realization_induction (z : IntegralMatrixRealization L c a) {M : Type} [AddCommGroup M] {f g : complex_coordinate_condition n K →+ M}
    (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, f y = g y) (y : complex_coordinate_condition n K) : f y = g y := by
  have m : y ∈ ⨆ i : Set.Icc (-c : ℤ) c, wt L a i := by rw [iSup_subtype]; exact z.ge trivial
  exact Submodule.iSup_induction _ (motive := fun y => f y = g y) m (fun i => h i (abs_le.2 i.2)) (by simp)
    fun x y p q => by rw [map_add, map_add, p, q]
theorem homogeneous_relation_matrix {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B :=
  ext fun i j => by simpa using congrFun (h j) i
theorem matrix_ext_on_ad_eigenspaces (z : IntegralMatrixRealization L c a) {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, A *ᵥ y = B *ᵥ y) :
    A = B := homogeneous_relation_matrix fun _ => integral_realization_induction z (f := A.mulVecLin.toAddMonoidHom) (g := B.mulVecLin.toAddMonoidHom) h _
theorem mul_vec_mem_weight_space {A : transform_compatible n K} (h : A * ad L K a = ad L K a * A) (m : y ∈ wt L a i) : A *ᵥ y ∈ wt L a i := fixed_or_fixed_iff_ad_eigenvalue.2 (by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 m, mulVec_smul])
theorem commute_of_scalar_on_weight_spaces (z : IntegralMatrixRealization L c a) {g A : transform_compatible n K} {f : ℤ → K} (k : ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = f i • y)
    (h : A * ad L K a = ad L K a * A) : A * g = g * A := matrix_ext_on_ad_eigenspaces z fun i _ y m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, k i y m, k i _ (mul_vec_mem_weight_space h m), mulVec_smul]
theorem adjoint_matrix_mul_vec {e : transform_compatible n K} (h : e ∈ exists_common_valuation_denominator L K) (a : complex_coordinate_condition n K) : ad L K (e *ᵥ a) = e * ad L K a := homogeneous_relation_matrix fun j => by
  rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← h, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mulVec_neg, neg_neg, mulVec_mulVec]
variable {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T)
theorem ad_mul_vec_eq_sum_projections (h : a ∈ T) (y : complex_coordinate_condition n K) : ad L K a *ᵥ y = ∑ j, R.α j a • R.π j *ᵥ y := by
  have := (R.isolate_weight_component a h).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
  refine this.trans (sum_congr rfl fun j _ => ?_)
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
  rw [← e, mulVec_smul, ((R.isolate_weight_component a h).2 j).1, smul_comm]
theorem projection_zero_or_weight_eq (h : a ∈ T) (m : y ∈ wt L a i) (j : Fin R.m) : R.π j *ᵥ y = 0 ∨ R.α j a = i := by
  have := congrArg (R.π j *ᵥ ·) ((ad_mul_vec_eq_sum_projections R h y).symm.trans (fixed_or_fixed_iff_ad_eigenvalue.1 m))
  simp only [mulVec_sum, mulVec_smul] at this
  rw [sum_eq_single j (fun k _ d => ?_) (by simp)] at this
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
    rw [show R.π j *ᵥ R.π j *ᵥ y = R.π j *ᵥ y by rw [← e, mulVec_smul, (R.proj_comp_smul_add j).2.1], ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
    rw [← e, mulVec_smul, (R.proj_comp_smul_add k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem exists_bounded_integer_weight (h : a ∈ T) (z : IntegralMatrixRealization L c a) (j : Fin R.m) : ∃ k : ℤ, |k| ≤ c ∧ R.α j a = k := by_contra fun d => (R.proj_comp_smul_add j).1 (by
  rw [← (R.proj_comp_smul_add j).2.1, matrix_ext_on_ad_eigenspaces z (B := 0) fun i b y m => ((projection_zero_or_weight_eq R h m j).resolve_right fun e => d ⟨i, b, e⟩).trans
    (zero_mulVec _).symm, zero_mulVec])
end
section
variable {n : ℕ} {L : IntegralLieBracket n} {a : complex_coordinate_condition n ℂ} {c : ℕ} {u u' : ℂ} {g g' : transform_compatible n ℂ}
theorem coefficient_mul_convolution (h : WeightedAutomorphyFactor L a u g) (h' : WeightedAutomorphyFactor L a u' g') : WeightedAutomorphyFactor L a (u * u') (g * g') := fun i y m => by
  rw [← mulVec_mulVec, h' i y m, mulVec_smul, h i y m, smul_smul, mul_zpow, mul_comm]
theorem coefficient_eq_mul_exp (z : IntegralMatrixRealization L c a) (h : WeightedAutomorphyFactor L a u g) (h' : WeightedAutomorphyFactor L a u g') : g = g' := matrix_ext_on_ad_eigenspaces z fun i _ y m => (h i y m).trans (h' i y m).symm
theorem lie_automorphism_of_weighted_factor (z : IntegralMatrixRealization L c a) (u0 : u ≠ 0) (h : WeightedAutomorphyFactor L a u g) : SurjectiveParabolicLieEndomorphism L g := fun x =>
  integral_realization_induction z (f := (AddMonoidHom.mulLeft g).comp (matrix_to_derivation_polynomial L ℂ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight g).comp (matrix_to_derivation_polynomial L ℂ ∘ₗ mulVecLin g).toAddMonoidHom) (fun i _ x m => matrix_ext_on_ad_eigenspaces z fun j _ y m' => by
      change (g * ad L ℂ x) *ᵥ y = (ad L ℂ (g *ᵥ x) * g) *ᵥ y
      rw [← mulVec_mulVec, ← mulVec_mulVec, h (i + j) _ (fixed_or_fixed_iff_ad_eigenvalue.2 (by
        rw [exists_section_derivative_matrix, fixed_or_fixed_iff_ad_eigenvalue.1 m, fixed_or_fixed_iff_ad_eigenvalue.1 m', ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])), h i x m, h j y m', ad_smul_of_comm_ring,
        smul_mulVec, mulVec_smul, smul_smul, zpow_add₀ u0]) x
end
section
variable (v : Val ℂ) {r : ℝ} {u : ℂ}
theorem valuation_zpow_sub_one_le_1 (r1 : 1 ≤ r) (a : v.ν u ≤ r) (b : v.ν u⁻¹ ≤ r) {c : ℕ} {k : ℤ} (h : |k| ≤ c) : v.ν (u ^ k - 1) ≤ r ^ c := by
  refine (sub_eq_add_neg _ (1 : ℂ) ▸ v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ?_ (by simpa using one_le_pow₀ r1))
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) a _).trans (pow_le_pow_right₀ r1 (by simpa using h))
  · rw [← _root_.inv_zpow', zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) b _).trans (pow_le_pow_right₀ r1 (by simpa using h))
theorem valuation_pow_sub_one_le_1 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (m : ℕ) : v.ν (u ^ m - 1) ≤ r := by
  induction m with
  | zero => simpa using (v.ν.nonneg _).trans a
  | succ m h =>
    rw [show u ^ (m + 1) - 1 = (u ^ m - 1) * (u - 1) + ((u ^ m - 1) + (u - 1)) by ring]
    exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ((map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) (a.trans r1)).trans h))
      ((v.nonarchimedean_sum_le_one_mul _ _).trans (max_le h a)))
theorem valuation_zpow_sub_one_le_2 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (b : v.ν (u⁻¹ - 1) ≤ r) (k : ℤ) : v.ν (u ^ k - 1) ≤ r := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact zpow_natCast u m ▸ valuation_pow_sub_one_le_1 v r1 a m
  · rw [← _root_.inv_zpow', zpow_natCast]; exact valuation_pow_sub_one_le_1 v r1 b m
variable (pl : kernel_generator_valuation_condition_1) {q : ℕ} (q0 : 0 < q) (σ : ℂ ≃+* ℂ)
include pl q0
theorem valuation_le_inv_of_integral_mul (h : IsIntegral ℤ (q * u)) : v.ν (σ u) ≤ (v.ν q)⁻¹ := by
  have := (pl 2).2.1 v _ (map_isIntegral_int σ h)
  rw [map_mul, map_natCast, map_mul] at this
  exact (le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))).2 this |>.trans_eq (mul_one _)
theorem separating_coordinates_map {a b : Type} {A : Matrix a b ℂ} (h : inv_smul_labelled_row_array q A) : SeparatingLevelCoordinates v (v.ν q)⁻¹ (A.map σ) := fun i j => valuation_le_inv_of_integral_mul v pl q0 σ (h i j)
theorem one_le_log_norm_discr_sum : 1 ≤ (v.ν q)⁻¹ := by simpa using valuation_le_inv_of_integral_mul v pl q0 (.refl ℂ) (u := 1) (by simpa using isIntegral_natCast q)
end
theorem tor (pl : kernel_generator_valuation_condition_1) {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {δ : transform_compatible D.n ℚ} {R : EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral 𝔱)} {L : Equ_100} {q q₁ c : ℕ}
    (definable_coordinate_bounds : ArithmeticProjectorData x δ R L q) (d : q ∣ q₁) (q0 : 0 < q₁) {a : complex_coordinate_condition D.n ℂ} (h : a ∈ exists_uniform_bound_of_small_sq_integral 𝔱)
    (z : IntegralMatrixRealization D.L c a) : ∃ g : ℂ → transform_compatible D.n ℂ, ∀ u, u ≠ 0 → WeightedAutomorphyFactor D.L a u (g u) ∧ (∀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔱, g u *ᵥ s = s) ∧
      (∃ k ∈ G D.L ℂ, k.1 = g u ∧ k⁻¹.1 = g u⁻¹) ∧ ((∃ k : _ → ℤ, g u = 1 + ∑ j, (u ^ k j - 1) • R.π j) ∧ ∀ F, PeriodUniformization F →
        (∀ z ∈ L, star z = z → z ∈ F) → u ∈ L ⊔ F → u * star u = 1 → matrix_defined_over_coordinates F (g u)) ∧ ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) r,
        0 ≤ r → (∀ k : ℤ, |k| ≤ c → v.ν (σ u ^ k - 1) ≤ r) → SeparatingLevelCoordinates v (r * (v.ν q₁)⁻¹) ((g u - 1).map σ) := by
  choose k shifted_commutator_sandwich_eq_zero mul_106 using exists_bounded_integer_weight R h z
  have co : ∀ u, WeightedAutomorphyFactor D.L a u (1 + ∑ j, (u ^ k j - 1) • R.π j) := fun u i y m => by
    have e : ∀ f : ℤ → ℂ, ∑ j, f (k j) • R.π j *ᵥ y = f i • ∑ j, R.π j *ᵥ y := fun f => by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rcases projection_zero_or_weight_eq R h m j with e | e
      · rw [e, smul_zero, smul_zero]
      · rw [Int.cast_injective ((mul_106 j).symm.trans e)]
    have e' := (fixed_or_fixed_iff_ad_eigenvalue.1 m).symm.trans (ad_mul_vec_eq_sum_projections R h y)
    simp only [mul_106, e Int.cast] at e'
    simp only [add_mulVec, one_mulVec, sum_mulVec, smul_mulVec, e fun j => u ^ j - 1]
    rcases eq_or_ne i 0 with rfl | i0
    · simp
    · rw [← smul_right_injective _ (Int.cast_ne_zero.2 i0) e', sub_smul, one_smul, add_sub_cancel]
  refine ⟨_, fun u u0 => ⟨co u, fun s m => by simp [add_mulVec, sum_mulVec, smul_mulVec, fun j => (R.proj_comp_smul_add j).2.2.2 s m], ?_,
    ⟨⟨k, rfl⟩, fun F t r m e i j => AnalyticFieldExtensions_3.mem_base_of_star_fixed_in_sup definable_coordinate_bounds.pt.2.2 t r ?_ ?_⟩, fun v σ r tendsto_inv_pow_at_top_zero b i j => ?_⟩⟩
  · have e := coefficient_eq_mul_exp z (coefficient_mul_convolution (co u) (co u⁻¹)) (g' := 1) fun i y _ => by rw [mul_inv_cancel₀ u0, _root_.one_zpow, one_smul, one_mulVec]
    exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨⟨lie_automorphism_of_weighted_factor z u0 (co _), lie_automorphism_of_weighted_factor z (inv_ne_zero u0) (co _)⟩,
      mem_centralizer_iff_forall_mul_comm.2 fun w m => commute_of_scalar_on_weight_spaces z (co u) (m a)⟩, rfl, rfl⟩
  · rw [Matrix.add_apply, Matrix.sum_apply, one_apply]
    exact add_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (sum_mem fun l _ => mul_mem (sub_mem (zpow_mem m _) (one_mem _))
      ((le_sup_left : L ≤ _) ((definable_coordinate_bounds.pr l).2.2.1 i j)))
  · have inv : Function.Involutive R.polynomial_family_relation_of_det_bound := fun l => R.inj _ _ fun s m => by rw [((R.isolate_weight_component s m).2 _).2, ((R.isolate_weight_component s m).2 _).2, neg_neg]
    rw [Matrix.add_apply, Matrix.sum_apply, star_add, star_sum, ← inv.bijective.sum_comp fun l => ((u ^ k l - 1) • R.π l) i j]
    congr 1
    · rw [one_apply]; split_ifs <;> simp
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, ← (definable_coordinate_bounds.pr l).2.2.2.2.1, show k (R.polynomial_family_relation_of_det_bound l) = -k l from Int.cast_injective (α := ℂ) (by
      rw [Int.cast_neg, ← mul_106, ← mul_106, ((R.isolate_weight_component a h).2 _).2]), star_smul, star_sub, star_one, star_zpow₀,
      eq_inv_of_mul_eq_one_right e, _root_.inv_zpow', map_apply]
  · simp only [add_sub_cancel_left, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_sub,
      map_zpow₀, map_one]
    exact log_sum_le_weighted_fibre_sum _ (mul_nonneg tendsto_inv_pow_at_top_zero (inv_nonneg.2 (v.ν.nonneg _))) fun l _ => (map_mul _ _ _).trans_le
      (mul_le_mul (b _ (shifted_commutator_sandwich_eq_zero l)) (separating_coordinates_map v pl q0 σ (matrix_integrality_of_dvd (definable_coordinate_bounds.pr l).2.1 d) i j) (v.ν.nonneg _) tendsto_inv_pow_at_top_zero)
section
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q) {m : Type}
theorem complexify_map_aut {a b : Type} (A : Matrix a b ℚ) (σ : ℂ ≃+* ℂ) : (com_124 A).map σ = com_124 A := ext fun _ _ => map_ratCast σ _
theorem of_real_matrix_mul_1 {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : com_124 (A * B) = com_124 A * com_124 B :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem theta_lattice_compatibility {n : ℕ} : com_124 (1 : transform_compatible n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_eq_sum_conjugate_components (A : Matrix (Fin D₁.n) m ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul]
  rw [← Matrix.sum_mul, b.rat.2.2.2.2.2, Matrix.one_mul]
theorem rat_subring_hom_eq_cast {A B : Matrix (Fin D₁.n) m ℚ} (h : b.J' * com_124 A = b.J' * com_124 B) : A = B :=
  Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((matrix_eq_sum_conjugate_components b (com_124 A)).trans ((sum_congr rfl fun σ _ => by
    rw [← complexify_map_aut A σ, ← complexify_map_aut B σ, ← Matrix.map_mul, h, Matrix.map_mul]).trans (matrix_eq_sum_conjugate_components b (com_124 B)).symm))
theorem projection_mul_complexified_inclusion : b.J' * com_124 (finite_type_countable_fibre_relations ℚ b.ι) = ε := by
  have := congrArg (b.J' * ·) b.sec_103.2.2.2.1
  simp only [← Matrix.mul_assoc, b.sec_103.1, b.sec_103.2.2.1] at this
  exact (congrArg _ (ext fun _ _ => Rat.cast_intCast _)).trans this
theorem projection_intertwines_ad (e : ε ∈ exists_common_valuation_denominator D.L ℂ) (y : complex_coordinate_condition D₁.n ℂ) : b.J' * ad D₁.L ℂ y = ad D.L ℂ (b.J' *ᵥ y) * b.J' := by
  have := congrArg (b.J' * ·) ((adjoint_matrix_mul_vec b.sec_103.2.2.2.2.1 y).symm.trans ((congrArg _ (mulVec_mulVec _ _ _).symm).trans (b.sec_103.2.2.2.2.2.2 _)))
  simp only [← Matrix.mul_assoc, b.sec_103.1, b.sec_103.2.2.1] at this
  rw [this, e, Matrix.mul_assoc, b.sec_103.2.2.1]
theorem ope_100 {X : GL (Fin D₁.n) ℂ} {Y : GL (Fin D.n) ℂ} {J : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : J * X.1 = Y.1 * J) :
    J * X⁻¹.1 = Y⁻¹.1 * J := by
  rw [← Matrix.one_mul (J * _), ← Y.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1, ← h, Matrix.mul_assoc, X.mul_inv, Matrix.mul_one]
theorem power_series_map_of_derivations (pl : kernel_generator_valuation_condition_1) {l : IntegralFieldRealization} (v : PadicComplexValuation l) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) {X : transform_compatible D₁.n ℚ_[l]} (h : ∀ σ : ℂ ≃+* ℂ, ∃ Y : transform_compatible D.n ℂ,
    b.J'.map σ * X.map v.κ = Y * b.J'.map σ ∧ SeparatingLevelCoordinates v.toVal r (Y - 1)) : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (max ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) 1) X := by
  have p := inv_nonneg.2 (v.ν.nonneg q)
  have : SeparatingLevelCoordinates v.toVal ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) (X.map v.κ - 1) := fun i j => by
    rw [matrix_eq_sum_conjugate_components b (_ - 1), Matrix.sum_apply]
    refine log_sum_le_weighted_fibre_sum _ (by positivity) fun σ _ => (separating_coordinates_map _ pl b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 σ b.rat.2.2.1).mul ?_ p (by positivity) i j
    obtain ⟨Y, e, k⟩ := h σ
    simpa only [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_one, Matrix.one_mul] using
      k.mul (separating_coordinates_map _ pl b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 σ b.rat.2.2.2.1) tendsto_inv_pow_at_top_zero p
  exact fun i j => (v.nm _).ge.trans (by
    simpa using (separating_level_coordinates_mono_1 this (le_max_left _ _)).add (separating_level_coordinates_mono_1 separating_identity (le_max_right _ _)) i j)
end
end finite_scale_index.finitary_prime_condition.IntegralMatrix
