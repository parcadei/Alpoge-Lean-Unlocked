import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace abs_val_condition_of_intermediate_field

theorem finprod_pos {α : Type} (g : α → ℝ) (hg : ∀ a, 0 < g a) : 0 < ∏ᶠ a, g a := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_pos fun a _ => hg a
  · exact one_pos

theorem log_height_eq_sum_places {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : x ≠ 0) :
    Height.logHeight x = ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (x i)) +
      ∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (x i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hinf : ∀ v : InfinitePlace K, 0 < ⨆ i, v (x i) := fun v =>
    lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj) (Finite.le_ciSup_of_le j le_rfl)
  have hfin : ∀ v : FinitePlace K, 0 < ⨆ i, v (x i) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj) (Finite.le_ciSup_of_le j le_rfl)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hinf v).ne')
      (finprod_pos _ hfin).ne',
    Real.log_prod (fun v _ => pow_ne_zero _ (hinf v).ne'), Real.log_finprod hfin]
  simp only [Real.log_pow]

theorem unit_family_place_bound {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace K => Real.log (⨆ i, v (x i))).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have : Nonempty {j // x j ≠ 0} := ⟨⟨j, hj⟩⟩
  have hm : Function.HasFiniteMulSupport fun v : FinitePlace K => ⨆ i : {j // x j ≠ 0}, v (x i) :=
    Function.HasFiniteMulSupport.iSup fun i => FinitePlace.hasFiniteMulSupport i.2
  refine Set.Finite.subset (s := Function.mulSupport _) hm ?_
  intro v wed_100
  simp only [Function.mem_support, Function.mem_mulSupport] at wed_100 ⊢
  rw [← Finite.iSup_eq_iSup_subtype hx]
  intro h1
  exact wed_100 (by rw [h1, Real.log_one])

theorem finite_place_fiber_formula {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (f : FinitePlace E → FinitePlace K) (t : FinitePlace E → ℕ)
    (S : FinitePlace K → Finset (FinitePlace E)) (hS1 : ∀ l v, v ∈ S l ↔ f v = l)
    (hS2 : ∀ l, ∑ v ∈ S l, t v = finrank K E) (ψ : FinitePlace K → ℝ)
    (hψ : (Function.support ψ).Finite) :
    ∑ᶠ w, (t w : ℝ) * ψ (f w) = finrank K E * ∑ᶠ l, ψ l := by
  classical
  have hsupp : Function.support (fun w => (t w : ℝ) * ψ (f w)) ⊆ ↑(hψ.toFinset.biUnion S) := by
    intro w hw
    have h1 : ψ (f w) ≠ 0 := right_ne_zero_of_mul hw
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
      Function.mem_support, exists_prop]
    exact ⟨f w, h1, (hS1 (f w) w).mpr rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset ψ (s := hψ.toFinset) (by simp), Finset.sum_biUnion,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_congr rfl (g := fun w => (t w : ℝ) * ψ l) fun w hw => by
      rw [(hS1 l w).mp hw], ← Finset.sum_mul, ← Nat.cast_sum, hS2 l]
  · intro l _ l' _ hll'
    exact Finset.disjoint_left.mpr fun w h1 h2 =>
      hll' (((hS1 l w).mp h1).symm.trans ((hS1 l' w).mp h2))

theorem log_height_algebra_map {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (hI : absolute_value_condition_50) (hF : absolute_value_bound_26) {ι : Type} [Finite ι] (x : ι → K) :
    Height.logHeight (fun i => algebraMap K E (x i)) = finrank K E * Height.logHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨j⟩
  have hx' : (fun i => algebraMap K E (x i)) ≠ 0 :=
    Function.ne_iff.mpr ⟨j, by simpa using hj⟩
  rw [log_height_eq_sum_places hx, log_height_eq_sum_places hx', mul_add]
  congr 1
  · exact hI K E fun l => Real.log (⨆ i, l (x i))
  · obtain ⟨f, t, -, hft, hS⟩ := hF K E
    choose S hS1 hS2 using hS
    have key : ∀ w : FinitePlace E, Real.log (⨆ i, w (algebraMap K E (x i))) =
        (t w : ℝ) * Real.log (⨆ i, f w (x i)) := by
      intro w
      have ten_101 : (⨆ i, w (algebraMap K E (x i))) = (⨆ i, f w (x i)) ^ t w := by
        simp only [hft]
        obtain ⟨i0, mul_vec_mem_kernel⟩ := exists_eq_ciSup_of_finite (f := fun i => f w (x i))
        have hle : ∀ i, f w (x i) ≤ f w (x i0) := fun i =>
          (Finite.le_ciSup_of_le (f := fun i => f w (x i)) i le_rfl).trans mul_vec_mem_kernel.ge
        rw [← mul_vec_mem_kernel]
        exact le_antisymm (ciSup_le fun i => pow_le_pow_left₀ (apply_nonneg _ _) (hle i) _)
          (Finite.le_ciSup_of_le i0 le_rfl)
      rw [ten_101, Real.log_pow]
    simp only [key]
    exact finite_place_fiber_formula f t S hS1 hS2 _ (unit_family_place_bound hx)

end abs_val_condition_of_intermediate_field

theorem abs_val_condition_of_intermediate_field : factorial_number_field_height_condition := by
  intro hI hF E _ _ _ ι _ a
  let x : ι → base_field := fun i => up (a i)
  let φ : E →ₐ[ℚ] base_field := (algebraMap E base_field).toRatAlgHom
  have hle : coordinate_field_2 x ≤ φ.fieldRange := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, rfl⟩
  let ψ : coordinate_field_2 x →ₐ[ℚ] E := φ.equivFieldRange.symm.toAlgHom.comp
    (IntermediateField.inclusion hle)
  let _ : Algebra (coordinate_field_2 x) E := ψ.toRingHom.toAlgebra
  have : IsScalarTower ℚ (coordinate_field_2 x) E :=
    IsScalarTower.of_algebraMap_eq fun q => (ψ.commutes q).symm
  let y : ι → coordinate_field_2 x := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hy : ∀ i, algebraMap (coordinate_field_2 x) E (y i) = a i := by
    intro i
    change φ.equivFieldRange.symm (IntermediateField.inclusion hle (y i)) = a i
    rw [AlgEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  have exists_weighted_homogeneous_monic_relation : (finrank ℚ (coordinate_field_2 x) : ℝ) * finrank (coordinate_field_2 x) E = finrank ℚ E := by
    exact_mod_cast Module.finrank_mul_finrank ℚ (coordinate_field_2 x) E
  have hpos : (finrank ℚ (coordinate_field_2 x) : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := coordinate_field_2 x)).ne'
  have h1 : Height.logHeight a =
      finrank (coordinate_field_2 x) E * Height.logHeight y := by
    rw [← abs_val_condition_of_intermediate_field.log_height_algebra_map hI hF y]
    exact congrArg Height.logHeight (funext fun i => (hy i).symm)
  rw [h1, height_1, ← exists_weighted_homogeneous_monic_relation]
  change _ = _ * (Height.logHeight y / (finrank ℚ (coordinate_field_2 x) : ℝ))
  field_simp

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
