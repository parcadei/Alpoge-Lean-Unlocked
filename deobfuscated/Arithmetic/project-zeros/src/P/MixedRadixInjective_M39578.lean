module

public import P.ConfigurationMapNormalization_M98452
public import P.BilinearFormLowerBound_M98193
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ResidueRingCounting
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mixed_radix_injective_3 {m q : ℕ} [NeZero m] {v₁ v₂ : ZMod m} {θ₁ θ₂ : Fin (q / m)}
    (h : ((v₁.val + m * (θ₁ : ℕ) : ℕ) : ZMod q) = ((v₂.val + m * (θ₂ : ℕ) : ℕ) : ZMod q)) :
    v₁ = v₂ ∧ θ₁ = θ₂ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ (v : ZMod m) (θ : Fin (q / m)), v.val + m * (θ : ℕ) < q := fun v θ => by
    have wed_100 := ZMod.val_lt v
    have hθ : (θ : ℕ) + 1 ≤ q / m := θ.2
    calc v.val + m * (θ : ℕ) < m + m * (θ : ℕ) := by omega
      _ = m * ((θ : ℕ) + 1) := by ring
      _ ≤ m * (q / m) := Nat.mul_le_mul_left _ hθ
      _ ≤ q := Nat.mul_div_le q m
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (hlt _ _), ZMod.val_cast_of_lt (hlt _ _)] at h2
  have hv1 := ZMod.val_lt v₁
  have polynomial_span_condition_holds := ZMod.val_lt v₂
  have e1 : v₁.val = v₂.val := by
    have h3 := congrArg (· % m) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt polynomial_span_condition_holds] at h3
    exact h3
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  have h4 : m * (θ₁ : ℕ) = m * (θ₂ : ℕ) := by omega
  exact Nat.eq_of_mul_eq_mul_left hm0 h4

theorem basis_repr_sum_smul {D O : Type} [Fintype D] [DecidableEq D] [CommRing O] (b : Module.Basis D ℤ O)
    (c : D → ℤ) (j : D) : b.repr (∑ i, c i • b i) j = c j := by
  rw [← b.equivFun_symm_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

open Classical in
theorem exists_finite_encoding_of_pow_le (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
      (Q : characteristic_locus → Θ) (dec : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) × Θ → mem_of_coordinate_extension w.D q),
      Function.Injective dec ∧ siegel_uniformization_1 (exi_114 (fun o i => E i o) Q) ∧
        w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.conjugate_integer_family 1 X) ∧
        thi_100 (fun o => X o ≠ dec ((fun i => E i o), Q o)) ≤
          (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  set m := (P : ℕ) ^ n with h_arg_5314
  let h_loc_6265 : Unit → characteristic_locus → mem_of_coordinate_extension w.D q := fun _ => X
  have h_loc_20584 : siegel_uniformization_1 fun o (α : Unit) => h_loc_6265 α o :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.funUnique Unit (mem_of_coordinate_extension w.D q)).symm
  obtain ⟨F, Q', h_loc_3372, -, h_loc_9509⟩ := residue_uniformization_estimate (m := m) (fun _ : Unit => w.is_transcendence_basis_sum_elim 1) (q := fun _ => q) h_loc_20584
    (Z := fun _ : characteristic_locus => ()) (Ari_102.PrimeLocalAnalysis.ResidueSums.loc_const ()) (Ari_102.PrimeLocalAnalysis.ResidueSums.indep_const_of_loc h_loc_20584.1)
    (fun _ => hm)
  let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hP n
  let frame_kernel_comparison := Equiv.ofBijective _ hb
  have hinv : ∀ x, frame_kernel_comparison.symm (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 x) = x := fun x => frame_kernel_comparison.symm_apply_apply x
  let G : (Unit → mem_of_coordinate_extension w.D m × (w.D → Fin (q / m))) ≃
      ((Unit × (L ≃ₐ[ℚ] L) → ZMod m) × (w.D → Fin (q / m))) :=
    { toFun := fun f => (fun i => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (f ()).1 i.2, (f ()).2)
      invFun := fun g _ => (frame_kernel_comparison.symm fun τ => g.1 ((), τ), g.2)
      left_inv := fun f => by
        funext u
        cases u
        simp only [hinv]
      right_inv := fun g => by
        refine Prod.ext ?_ rfl
        funext i
        obtain ⟨u, τ⟩ := i
        cases u
        exact congrFun (frame_kernel_comparison.apply_symm_apply fun τ => g.1 ((), τ)) τ }
  have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun o (i : Unit × (L ≃ₐ[ℚ] L)) => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F () o) i.2)
      fun o => Q' () o) :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3372 G
  have hlo_168 : ∀ o, exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o) = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F () o) +
      (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j →
      ∀ j, (((X o j).val : ℕ) : ℤ) = (((F () o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q' () o j : ℕ) : ℤ) := by
    intro o ho j
    have h1 := congrArg (fun x => (w.is_transcendence_basis_sum_elim 1).repr x j) ho
    simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, repr_lift_apply, basis_repr_sum_smul,
      smul_eq_mul] at h1
    exact h1
  have hrd : ∀ a, w.pow_100 P n a = w.prime_power_reduction P hP n a := fun a => by
    unfold FlatUltrafilterModel.pow_100
    split_ifs
    rfl
  refine ⟨w.D → Fin (q / m), inferInstance, inferInstance,
    fun i o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F () o) i.2, fun o => Q' () o,
    fun p j => (((frame_kernel_comparison.symm fun τ => p.1 ((), τ)) j).val + m * ((p.2 j : Fin (q / m)) : ℕ) : ℕ),
    ?_, ?_, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · intro p₁ p₂ h12
    have hj : ∀ j, (frame_kernel_comparison.symm fun τ => p₁.1 ((), τ)) j = (frame_kernel_comparison.symm fun τ => p₂.1 ((), τ)) j ∧ p₁.2 j = p₂.2 j :=
      fun j => mixed_radix_injective_3 (congrFun h12 j)
    have h1 : (frame_kernel_comparison.symm fun τ => p₁.1 ((), τ)) = frame_kernel_comparison.symm fun τ => p₂.1 ((), τ) := funext fun j => (hj j).1
    have h_loc_21736 := frame_kernel_comparison.symm.injective h1
    refine Prod.ext (funext fun i => ?_) (funext fun j => (hj j).2)
    obtain ⟨u, τ⟩ := i
    cases u
    exact congrFun h_loc_21736 τ
  · convert h_loc_7251 using 1
  · convert Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_7251 using 1
  · have hsub : ∀ o, real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F () o) τ' ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 X o) →
        exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o) ≠ exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j := by
      intro o ho heq
      apply ho
      rw [hrd]
      show _ = (w.prime_power_reduction P hP n) (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o))
      rw [heq]
      change _ = coordinate_polynomials_1 τ' (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j)
      rw [map_add, map_zsmul, zsmul_eq_mul]
      simp only [Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      rw [map_adjoint_residual_eq_sum]
      simp only [real_linear_of_complex_matrix, ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (h_loc_9509 ())
  · have hsub : ∀ o, X o ≠ (fun j => ((((frame_kernel_comparison.symm fun τ => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F () o) τ) j).val +
        m * ((Q' () o j : Fin (q / m)) : ℕ) : ℕ) : ZMod q)) →
        exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o) ≠ exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.is_transcendence_basis_sum_elim 1 j := by
      intro o ho heq
      apply ho
      funext j
      have h1 := hlo_168 o heq j
      have h2 : (X o j).val = (F () o j).val + m * (Q' () o j : ℕ) := by exact_mod_cast h1
      rw [show (frame_kernel_comparison.symm fun τ => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 (F () o) τ) = F () o from hinv _, ← h2,
        ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (h_loc_9509 ())

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ResidueRingCounting
