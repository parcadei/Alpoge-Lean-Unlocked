import P.TendstoOfFlatValuationTransfer_M88342

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.OrderedFamilyIso
open Matrix TwoPointTestFunction
open L (SurjectiveParabolicLieEndomorphism matrix_to_derivation_polynomial ad_mul_vec_eq_neg_swap)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {T S : Submodule K (complex_coordinate_condition n K)} {A B e f f' g g' : transform_compatible n K}
section
variable (R : EquivariantProjection L T)
theorem dependent_pair_germ_bound (i) (y : complex_coordinate_condition n K) : ∃ c : K, R.π i *ᵥ y = c • R.z i :=
  (Submodule.mem_span_singleton.1 ((R.dec y).2 i)).imp fun _ h => h.symm
theorem ad_mul_vec_eq_sum_root_projections {s} (m : s ∈ T) (y : complex_coordinate_condition n K) : ad L K s *ᵥ y = ∑ i, R.α i s • R.π i *ᵥ y := by
  have e := (R.isolate_weight_component s m).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at e
  refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨c, h⟩ := dependent_pair_germ_bound R i y
  rw [h, mulVec_smul, ((R.isolate_weight_component s m).2 i).1, smul_comm]
theorem root_projection_commutator {s} (m : s ∈ T) (j) (y : complex_coordinate_condition n K) : R.π j *ᵥ ad L K s *ᵥ y = R.α j s • R.π j *ᵥ y := by
  rw [ad_mul_vec_eq_sum_root_projections R m, mulVec_sum, Finset.sum_eq_single j (fun i _ d => ?_) (by simp)]
  · obtain ⟨c, h⟩ := dependent_pair_germ_bound R j y
    rw [h, mulVec_smul, mulVec_smul, (R.proj_comp_smul_add j).2.1]
  · obtain ⟨c, h⟩ := dependent_pair_germ_bound R i y
    rw [h, mulVec_smul, mulVec_smul, (R.proj_comp_smul_add i).2.2.1 j d.symm, smul_zero, smul_zero]
theorem exists_rescaled_parameter_bounds [CharZero K] (i) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨_, (R.co i).1, by rw [((R.co i).2.2 i).1, (R.co i).2.1]; norm_num⟩
variable [CharZero K] (a : ∀ s ∈ T, A * ad L K s = ad L K s * A)
include a
theorem exists_branched_fibers_and_pullback (i) : ∃ c : K, A *ᵥ R.z i = c • R.z i := by
  have k : ∀ s ∈ T, ad L K s *ᵥ A *ᵥ R.z i = R.α i s • A *ᵥ R.z i := fun s m => by
    rw [mulVec_mulVec, ← a s m, ← mulVec_mulVec, ((R.isolate_weight_component s m).2 i).1, mulVec_smul]
  obtain ⟨s, m, d⟩ := exists_rescaled_parameter_bounds R i
  have e := (k s m).symm.trans (ad_mul_vec_eq_sum_root_projections R m _)
  rw [Finset.sum_eq_single i (fun j _ q => ?_) (by simp)] at e
  · exact (dependent_pair_germ_bound R i _).imp fun _ h => (smul_right_injective _ d e).trans h
  · refine smul_eq_zero_of_right _ (by_contra fun z => q (R.inj j i fun s m => smul_left_injective K z ?_))
    exact (root_projection_commutator R m j _).symm.trans (by rw [k s m, mulVec_smul])
include R
theorem tor : ∀ s ∈ T, A *ᵥ s ∈ T := fun y u => by
  have := (R.dec (A *ᵥ y)).1
  rwa [Finset.sum_eq_zero fun j _ => ?_, sub_zero] at this
  obtain ⟨s, m, d⟩ := exists_rescaled_parameter_bounds R j
  have e := root_projection_commutator R m j (A *ᵥ y)
  rw [mulVec_mulVec y, ← a s m, ← mulVec_mulVec, (R.isolate_weight_component s m).1 y u, mulVec_zero, mulVec_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left d
theorem commute_local_parameter_pow (b : SurjectiveParabolicLieEndomorphism L B) (t : ∀ s ∈ T, B *ᵥ s = s) : A * B = B * A := ext_iff_mulVec.2 fun y => by
  have m := (R.dec y).1
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y), mulVec_add, mulVec_add, mulVec_sum, mulVec_sum, ← mulVec_mulVec, ← mulVec_mulVec,
    t _ m, t _ (tor R a _ m)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨c, h⟩ := dependent_pair_germ_bound R i y
  obtain ⟨c₁, h₁⟩ := exists_branched_fibers_and_pullback R a i
  obtain ⟨c₂, h₂⟩ := exists_branched_fibers_and_pullback R (A := B) (fun s u => by rw [b s, t s u]) i
  simp only [h, ← mulVec_mulVec, mulVec_smul, h₁, h₂]
  rw [smul_comm c₁]
end
theorem intertwiner_maps_lower_weight_space {h : complex_coordinate_condition n K} (a : SurjectiveParabolicLieEndomorphism L A) (t : A *ᵥ h = h) (i) : lo L h i ≤ (lo L h i).comap A.mulVecLin :=
  iSup₂_le fun j q x m => (le_iSup₂_of_le (f := fun j (_ : j ≤ i) => wt L h j) j q le_rfl : wt L h j ≤ lo L h i)
    (Module.End.mem_eigenspace_iff.2 (show ad L K h *ᵥ A *ᵥ x = (j : K) • A *ᵥ x by
      conv_lhs => rw [← t, ← a.exists_integral_commutator_expansion, show ad L K h *ᵥ x = (j : K) • x from Module.End.mem_eigenspace_iff.1 m, mulVec_smul]))
theorem valuation_specialization_of_integral_generator {v : Val K} {h w : complex_coordinate_condition n K} {r : ℝ} (p : 0 ≤ r) (N : ∀ i, SquareCornerBounds v r (lo L w i) (lo L h i) ∧ SquareCornerBounds v r (lo L h i) (lo L w i))
    {k : GL (Fin n) K} (a : k ∈ bounded_linear_family L v 1) (t : k ∈ projection_sum_smul_eq_self w) : k ∈ preserves_product_and_polynomial L v h r := by
  have H : ∀ k : GL (Fin n) K, k ∈ bounded_linear_family L v 1 → k ∈ projection_sum_smul_eq_self w → SeparatingLevelCoordinates v 1 k.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → Ari_100 v s x →
      ∃ y ∈ lo L h i, Ari_100 v s y ∧ Ari_100 v (|r| * s) (k.1 *ᵥ x - y) := fun k a t => ⟨a.2.1.1, fun i x m s q b => by
    have c : SeparatingLevelCoordinates v 1 k.1 := a.2.1.1
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := (N i).2 x m s q b
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := (N i).1 (k.1 *ᵥ y) (intertwiner_maps_lower_weight_space (mem_weight_space_iff.1 a.1).1 (mem_iff_fixed.1 t) i mixed_anticommutator_eq_scaled_delta) s q
      (one_mul s ▸ c.exi_110 y2 one_pos.le q)
    refine ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, ?_⟩
    rw [abs_of_nonneg p, show k.1 *ᵥ x - z = k.1 *ᵥ (x - y) + (k.1 *ᵥ y - z) by rw [mulVec_sub]; abel]
    exact Ari_100.add (one_mul (r * s) ▸ c.exi_110 h_le_4472 one_pos.le (mul_nonneg p q)) unit_equation_ratio_height_le⟩
  exact ⟨H k a t, H k⁻¹ (inv_mem a) (inv_mem t)⟩
theorem mab_100 {v : Val K} {r : ℝ} (p : 0 ≤ r) (P : Submodule K (complex_coordinate_condition n K)) : SquareCornerBounds v r P P := fun x m s q b =>
  ⟨x, m, b, fun i => by simpa using mul_nonneg p q⟩

variable (L S) in
def FourierJacobiConditions (f : transform_compatible n K) : Prop := f * f = f ∧ fᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * f ∧ (∀ x, f *ᵥ x ∈ S) ∧
  ∀ a ∈ S, f * ad L K a * f = ad L K a * f
variable (L S) in
def FiniteEvaluationScheme (f : transform_compatible n K) : Prop := FourierJacobiConditions L S f ∧ f ≠ 0 ∧ ∀ f', FourierJacobiConditions L S f' → f * f' = 0 ∨ f' * f = f
theorem FourierJacobiConditions.exists_alg_equiv_of_fixed_values (w : FourierJacobiConditions L S f) (i : g * g' = 1) (i' : g' * g = 1) (a : SurjectiveParabolicLieEndomorphism L g) (s : ∀ x ∈ S, g *ᵥ x ∈ S) (s' : ∀ x ∈ S, g' *ᵥ x ∈ S) :
    FourierJacobiConditions L S (g * f * g') := by
  have c : ∀ X : transform_compatible n K, g' * (g * X) = X := fun X => by rw [← mul_assoc, i', one_mul]
  have shifted_commutator_sandwich_eq_zero : gᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * g' := by conv_rhs => rw [← a.scaled_mul_mem_filtration i, mul_assoc, i, mul_one]
  have mul_106 : g'ᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * g := by conv_rhs => rw [← (a.exi_104 i).scaled_mul_mem_filtration i', mul_assoc, i', mul_one]
  refine ⟨?_, ?_, fun x => ?_, fun x m => ?_⟩
  · simp only [mul_assoc, c]
    rw [← mul_assoc f, w.1]
  · simp only [transpose_mul, mul_assoc, shifted_commutator_sandwich_eq_zero]
    rw [← mul_assoc fᵀ, w.2.1, mul_assoc, ← mul_assoc g'ᵀ, mul_106, mul_assoc]
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact s _ (w.2.2.1 _)
  · have t : ∀ Y, f * (ad L K (g' *ᵥ x) * (f * Y)) = ad L K (g' *ᵥ x) * (f * Y) := fun Y => by
      simp only [← mul_assoc, w.2.2.2 _ (s' x m)]
    have e := a.adjoint_matrix_eq i (g' *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at e
    simp only [e, mul_assoc, c, t]
theorem FiniteEvaluationScheme.trdeg_of_independent_coordinate_polynomials (m : FiniteEvaluationScheme L S f) (Φ Ψ : transform_compatible n K → transform_compatible n K) (u : ∀ a b, Φ (a * b) = Φ a * Φ b) (z : ∀ a, Φ a = 0 ↔ a = 0)
    (i : ∀ a, Φ (Ψ a) = a) (h : ∀ a, FourierJacobiConditions L S a → FourierJacobiConditions L S (Φ a)) (h' : ∀ a, FourierJacobiConditions L S a → FourierJacobiConditions L S (Ψ a)) : FiniteEvaluationScheme L S (Φ f) :=
  ⟨h _ m.1, mt (z f).1 m.2.1, fun a w => (m.2.2 _ (h' a w)).imp (fun e => by rw [← i a, ← u, z, e]) fun e => by rw [← i a, ← u, e]⟩
theorem FiniteEvaluationScheme.exists_alg_equiv_of_fixed_values (m : FiniteEvaluationScheme L S f) (i : g * g' = 1) (i' : g' * g = 1) (a : SurjectiveParabolicLieEndomorphism L g) (s : ∀ x ∈ S, g *ᵥ x ∈ S) (s' : ∀ x ∈ S, g' *ᵥ x ∈ S) :
    FiniteEvaluationScheme L S (g * f * g') := by
  have c : ∀ X : transform_compatible n K, g' * (g * X) = X := fun X => by rw [← mul_assoc, i', one_mul]
  have c' : ∀ X : transform_compatible n K, g * (g' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  exact m.trdeg_of_independent_coordinate_polynomials (g * · * g') (g' * · * g) (fun _ _ => by simp only [mul_assoc, c])
    (fun x => ⟨fun e => by simpa only [mul_assoc, c, i', mul_one, mul_zero, zero_mul] using congrArg (g' * · * g) e,
      fun e => by simp only [e, mul_zero, zero_mul]⟩) (fun _ => by simp only [mul_assoc, c', i, mul_one])
    (fun _ w => w.exists_alg_equiv_of_fixed_values i i' a s s') fun _ w => w.exists_alg_equiv_of_fixed_values i' i (a.exi_104 i) s' s
section
variable (σ : K ≃+* K)
theorem theta_data_image {m : ℕ} (A : Matrix (Fin m) (Fin n) K) (x : complex_coordinate_condition n K) : A.map σ *ᵥ σ ∘ x = σ ∘ (A *ᵥ x) :=
  funext fun i => ((σ : K →+* K).map_mulVec A x i).symm
theorem ad_map_automorphism (x : complex_coordinate_condition n K) : ad L K (σ ∘ x) = (ad L K x).map σ := map_matrix_ad (σ : K →+* K) x
theorem equiv_comp_symm_coordinates (x : complex_coordinate_condition n K) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem adjoint_orbit_approximation_mul (A B : transform_compatible n K) : A.map σ * B.map σ = (A * B).map σ := (Matrix.map_mul (f := σ)).symm
variable (s : ∀ τ : K ≃+* K, ∀ x ∈ S, τ ∘ x ∈ S)
include s
theorem FourierJacobiConditions.map (w : FourierJacobiConditions L S f) : FourierJacobiConditions L S (f.map σ) := by
  have k : (scaled_mul_mem_filtration L K).map σ = scaled_mul_mem_filtration L K := Matrix.ext fun _ _ => map_intCast σ _
  refine ⟨by rw [adjoint_orbit_approximation_mul, w.1], by rw [← k, ← transpose_map, adjoint_orbit_approximation_mul, adjoint_orbit_approximation_mul, w.2.1], fun x => ?_, fun x m => ?_⟩
  · rw [← equiv_comp_symm_coordinates σ x, theta_data_image]
    exact s _ _ (w.2.2.1 _)
  · rw [← equiv_comp_symm_coordinates σ x, ad_map_automorphism, adjoint_orbit_approximation_mul, adjoint_orbit_approximation_mul, adjoint_orbit_approximation_mul, w.2.2.2 _ (s _ _ m)]
theorem FiniteEvaluationScheme.map (m : FiniteEvaluationScheme L S f) : FiniteEvaluationScheme L S (f.map σ) := m.trdeg_of_independent_coordinate_polynomials (·.map σ) (·.map σ.symm) (fun _ _ => (adjoint_orbit_approximation_mul σ _ _).symm)
  (fun _ => ⟨fun e => Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ e i j), fun e => Matrix.ext fun i j => σ.map_eq_zero_iff.2 (congrFun₂ e i j)⟩)
  (fun _ => Matrix.ext fun _ _ => σ.apply_symm_apply _) (fun _ w => w.map σ s) fun _ w => w.map σ.symm s
end
theorem finite_evaluation_of_fourier_jacobi (m : WeightedIrreducibilityBounds L e) (w : FourierJacobiConditions L S e) : FiniteEvaluationScheme L S e := by
  obtain ⟨i, -, c, ⟨x, d⟩, m⟩ := m
  have eval_product_coeff_relation : ∀ y, e *ᵥ e *ᵥ y = e *ᵥ y := fun y => by rw [mulVec_mulVec, i]
  have k : ∀ {f : transform_compatible n K}, FourierJacobiConditions L S f → ∀ a ∈ S, ∀ y ∈ LinearMap.range f.mulVecLin, ad L K a *ᵥ y ∈ LinearMap.range f.mulVecLin :=
    fun {f} w a u _ ⟨y, q⟩ => ⟨ad L K a *ᵥ f *ᵥ y, by
      rw [← q, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, w.2.2.2 a u]⟩
  refine ⟨w, fun z => d (by rw [z, mul_zero]), fun f w' => (m (_ ⊓ LinearMap.range f.mulVecLin) inf_le_left fun a y u =>
    ⟨k w _ (w.2.2.1 a) y u.1, k w' _ (w.2.2.1 a) y u.2⟩).imp (fun z => ?_) fun z => ext_iff_mulVec.2 fun y => ?_⟩
  · refine (m (_ ⊓ ⨅ a, LinearMap.ker (ad L K (e *ᵥ a)).mulVecLin) inf_le_left fun a y u => ?_).elim
      (fun o => ext_iff_mulVec.2 fun y => ?_) fun o => (d (ext_iff_mulVec.2 fun y => ?_)).elim
    · rw [show ad L K (e *ᵥ a) *ᵥ y = 0 from (Submodule.mem_iInf _).1 u.2 a]
      exact zero_mem _
    · rw [zero_mulVec, ← mulVec_mulVec]
      refine o.le ⟨⟨_, rfl⟩, (Submodule.mem_iInf _).2 fun a => show ad L K (e *ᵥ a) *ᵥ e *ᵥ f *ᵥ y = 0 from ?_⟩
      have : ad L K (e *ᵥ a) *ᵥ f *ᵥ y = 0 := z.le ⟨by
        rw [ad_mul_vec_eq_neg_swap]
        exact neg_mem (k w _ (w'.2.2.1 y) _ ⟨a, rfl⟩), k w' _ (w.2.2.1 a) _ ⟨y, rfl⟩⟩
      rw [mulVec_mulVec, c _ (eval_product_coeff_relation a), ← mulVec_mulVec, this, mulVec_zero]
    · rw [zero_mulVec, ← mulVec_mulVec]
      exact (Submodule.mem_iInf _).1 (o.ge ⟨y, rfl⟩).2 x
  · obtain ⟨b, q⟩ := (z.ge ⟨y, rfl⟩).2
    rw [← mulVec_mulVec, ← show f *ᵥ b = e *ᵥ y from q, mulVec_mulVec, w'.1]
variable (d : (scaled_mul_mem_filtration L K).det ≠ 0)
include d
theorem swap (a : fᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * f) (a' : f'ᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * f') (e : f' * f = f) : f * f' = f :=
  ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← a, mul_assoc, ← a', ← mul_assoc, ← transpose_mul, e])
theorem FiniteEvaluationScheme.ske_100 (m : FiniteEvaluationScheme L S f) (m' : FiniteEvaluationScheme L S f') (q : f ≠ f') : f * f' = 0 := (m.2.2 f' m'.1).resolve_right fun e =>
  (m'.2.2 f m.1).elim (fun z => m.2.1 (e.symm.trans z)) fun e' => q ((swap d m.1.2.1 m'.1.2.1 e).symm.trans e')
theorem linear_independent_algebraic_base_change : LinearIndependent K (Subtype.val : {f // FiniteEvaluationScheme L S f} → transform_compatible n K) := linearIndependent_iff'.2 fun s c e i m => by
  have := congrArg (i.1 * ·) e
  simp only [Finset.mul_sum, mul_smul_comm, mul_zero] at this
  rw [Finset.sum_eq_single_of_mem i m fun j _ q => by rw [i.2.ske_100 d j.2 fun z => q (Subtype.ext z.symm), smul_zero], i.2.1.1] at this
  exact (smul_eq_zero.1 this).resolve_right i.2.2.1
theorem trace_span_of_paired_scalars {Γ : Type} [Group Γ] (r : Γ →* transform_compatible n K) (a : ∀ g, SurjectiveParabolicLieEndomorphism L (r g)) (s : ∀ g, ∀ x ∈ S, r g *ᵥ x ∈ S) : ∃ Γ₀ : Subgroup Γ,
    Γ₀.index ≠ 0 ∧ Γ₀.index ≤ (Module.finrank K (transform_compatible n K)).factorial ∧ ∀ g ∈ Γ₀, ∀ f, FiniteEvaluationScheme L S f → f * r g = r g * f := by
  have i : ∀ g, r g * r g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have i' : ∀ g, r g⁻¹ * r g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let act : MulAction Γ {f // FiniteEvaluationScheme L S f} :=
    { smul := fun g f => ⟨r g * f.1 * r g⁻¹, f.2.exists_alg_equiv_of_fixed_values (i g) (i' g) (a g) (s g) (s _)⟩
      one_smul := fun f => Subtype.ext (show r 1 * f.1 * r 1⁻¹ = f.1 by rw [inv_one, map_one, one_mul, mul_one])
      mul_smul := fun g g' f => Subtype.ext (show r (g * g') * f.1 * r (g * g')⁻¹ = r g * (r g' * f.1 * r g'⁻¹) * r g⁻¹ by
        simp only [_root_.mul_inv_rev, map_mul, mul_assoc]) }
  have fin := (linear_independent_algebraic_base_change (S := S) d).finite
  have exists_fintype_card_le := Fintype.ofFinite {f // FiniteEvaluationScheme L S f}
  refine ⟨(MulAction.toPermHom Γ {f // FiniteEvaluationScheme L S f}).ker, ?_, ?_, fun g m f u => ?_⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (Nat.card_perm.trans_le (Nat.factorial_le ?_))
    rw [Nat.card_eq_fintype_card]
    exact (linear_independent_algebraic_base_change d).fintype_card_le_finrank
  · have e : r g * f * r g⁻¹ = f := congrArg (fun p : Equiv.Perm {f // FiniteEvaluationScheme L S f} => (p ⟨f, u⟩).1) (MonoidHom.mem_ker.1 m)
    conv_lhs => rw [← e, mul_assoc, i', mul_one]
end finite_scale_index.finitary_prime_condition.OrderedFamilyIso
