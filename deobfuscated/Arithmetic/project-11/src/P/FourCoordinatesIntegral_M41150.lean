import P.PrimeDegreeCondition_M47634

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition.power_class_count_bound
open w_arith w_arith.Variants_1 w_arith.Variants_1.ExplicitInequalities_1 w_arith.Variants_1.ExplicitInequalities_1.Torsion_1 NumberField Module IntermediateField
  Polynomial CountingFields_1

variable {K : Type} [Field K] [Algebra K (AlgebraicClosure ℚ)] {l : ℕ} {z : K}
  {θ : AlgebraicClosure ℚ}

theorem four_coordinates_integral (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : IsIntegral K θ :=
  IsIntegral.of_pow hl (h ▸ isIntegral_algebraMap)

theorem finite_dimensional_adjoin_and_rank_bound (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : finrank K K⟮θ⟯ ≤ l := by
  rw [adjoin.finrank (four_coordinates_integral hl h)]
  have hd := minpoly.degree_le_of_ne_zero (A := K) θ (X_pow_sub_C_ne_zero hl z)
    (by simp [h])
  have := Polynomial.natDegree_le_natDegree hd
  rwa [natDegree_X_pow_sub_C] at this

theorem finite_dimensional_change_parameter (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (four_coordinates_integral hl h)

theorem adjoin_gen_eq_top_1 (θ : AlgebraicClosure ℚ) : K⟮AdjoinSimple.gen K θ⟯ = ⊤ := by
  have is_unit_of_matrix_base_change : (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val = K⟮θ⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : AlgebraicClosure ℚ) ∈ (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val := by
    rw [is_unit_of_matrix_base_change]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

variable [NumberField K]

theorem number_field_adjoin_integral (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : NumberField K⟮θ⟯ :=
  have := finite_dimensional_change_parameter hl h
  NumberField.of_module_finite K _

variable [IsScalarTower ℚ K (AlgebraicClosure ℚ)]

def restrict_scalars_ring_equiv (E : IntermediateField K (AlgebraicClosure ℚ)) :
    E ≃+* E.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem finite_dimensional_adjoin_root (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional ℚ ((K⟮θ⟯).restrictScalars ℚ) :=
  have := number_field_adjoin_integral hl h
  (NumberField.of_ringEquiv _ _ (restrict_scalars_ring_equiv K⟮θ⟯)).to_finiteDimensional

def subfield_of_power_mem (hl : 0 < l) (z : K) (h : θ ^ l = algebraMap K _ z) : Subfields_1 :=
  ⟨(K⟮θ⟯).restrictScalars ℚ, finite_dimensional_adjoin_root hl h⟩

def adjoin_power_subfield_equiv (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : K⟮θ⟯ ≃ₐ[ℚ] (subfield_of_power_mem hl z h).1 :=
  AlgEquiv.ofRingEquiv (f := restrict_scalars_ring_equiv K⟮θ⟯) fun x => by
    rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]
    exact map_ratCast _ x

theorem discr_subfield_eq_adjoin (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) [NumberField K⟮θ⟯] :
    discr (subfield_of_power_mem hl z h).1 = discr K⟮θ⟯ :=
  (discr_eq_discr_of_algEquiv _ (adjoin_power_subfield_equiv hl h)).symm

theorem prime_dvd_discr_imp_dvd_exponent (root : NumberFieldIdeals_1.ArithmeticModel.radical_discriminant_support) (hl : 0 < l) {m : ℕ}
    (hz : z ≠ 0) (hout : NumberFieldIdeals_1.ArithmeticModel.number_field_element_bound m l z)
    (hD : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) (h : θ ^ l = algebraMap K _ z) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (subfield_of_power_mem hl z h).1 → p ∣ l * m := by
  intro p hp hpd
  have := number_field_adjoin_integral hl h
  rw [discr_subfield_eq_adjoin hl h] at hpd
  rcases root K K⟮θ⟯ m l p z (AdjoinSimple.gen K θ) hz (Subtype.ext h)
      (adjoin_gen_eq_top_1 θ) hout hp hpd
    with h1 | h1
  · exact h1
  · exact Dvd.dvd.mul_left (hD p hp h1) l

open Classical in
theorem integral_adjoin_transfer_1 (roots : NumberFieldIdeals_1.ArithmeticModel.radical_class_card_bound) {ι : Type} [Fintype ι]
    (hl : 0 < l) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
    {θ : ι → AlgebraicClosure ℚ}
    (hθ : ∀ i, θ i ^ l = algebraMap K _ (z i)) (i₀ : ι) :
    (Finset.univ.filter fun i => subfield_of_power_mem hl (z i) (hθ i) = subfield_of_power_mem hl (z i₀) (hθ i₀)).card ≤
        l ^ l := by
  set s := Finset.univ.filter fun i => subfield_of_power_mem hl (z i) (hθ i) = subfield_of_power_mem hl (z i₀) (hθ i₀)
  have := finite_dimensional_change_parameter hl (hθ i₀)
  have hmem : ∀ i ∈ s, θ i ∈ K⟮θ i₀⟯ := fun i hi => by
    have h1 : K⟮θ i⟯ = K⟮θ i₀⟯ :=
      restrictScalars_injective ℚ (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    exact h1 ▸ mem_adjoin_simple_self K (θ i)
  have eva_108 : ∀ i, θ i ≠ 0 := fun i h0 => hz i ((algebraMap K (AlgebraicClosure ℚ)).injective
    (by rw [← hθ i, h0, zero_pow hl.ne', map_zero]))
  let θ' : s → K⟮θ i₀⟯ := fun i => ⟨θ i, hmem i i.2⟩
  have hcard := roots K K⟮θ i₀⟯ s l θ' hl
    (fun i => ⟨fun h0 => eva_108 i (congrArg Subtype.val h0), z i, Subtype.ext (hθ i).symm⟩)
    (fun i j ⟨y, hy⟩ => Subtype.ext (hdist i j ⟨y, (algebraMap K (AlgebraicClosure ℚ)).injective (by
      have h2 : algebraMap K (AlgebraicClosure ℚ) y = θ i / θ j := congrArg Subtype.val hy
      rw [map_mul, map_pow, h2, ← hθ i, ← hθ j, div_pow]
      field_simp [pow_ne_zero l (eva_108 j)])⟩))
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ l ^ finrank K K⟮θ i₀⟯ := hcard
    _ ≤ l ^ l := Nat.pow_le_pow_right hl (finite_dimensional_adjoin_and_rank_bound hl (hθ i₀))

theorem finrank_power_subfield (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (subfield_of_power_mem hl z h).1 = finrank ℚ K * finrank K K⟮θ⟯ := by
  have := finite_dimensional_change_parameter hl h
  rw [← (adjoin_power_subfield_equiv hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]

theorem rpow_inv_succ_le_self {l : ℝ} (hl : 1 ≤ l) (g : ℕ) : l ^ (1 / (g + 1 : ℝ)) ≤ l := by
  calc l ^ (1 / (g + 1 : ℝ)) ≤ l ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hl
            (div_le_one_of_le₀ (by linarith [g.cast_nonneg (α := ℝ)])
          (by positivity))
    _ = l := Real.rpow_one l

end ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition.power_class_count_bound

namespace ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
open w_arith w_arith.Variants_1 w_arith.Variants_1.ExplicitInequalities_1 w_arith.Variants_1.ExplicitInequalities_1.Torsion_1 NumberField Module CountingFields_1
  power_class_count_bound

theorem subfield_degree_estimate : arithmetic_condition_5 := by
  intro C root roots integral_series_of_derivative_unit d l g hl K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  have h_loc_9470 : 0 < d := hd ▸ Module.finrank_pos
  set ε : ℝ := 1 / (g + 1 : ℝ)
  let Φ : ι → Subfields_1 := fun i => power_class_count_bound.subfield_of_power_mem hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have hlo_133 : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ l ^ l := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact power_class_count_bound.integral_adjoin_transfer_1 roots hl (fun i => (hz i).1) hdist hθ i₀
  have hcard : Fintype.card ι ≤ T.card * l ^ l := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ hlo_133
  have exists_weighted_homogeneous_monic_relation : ∀ F ∈ T, ∃ j ≤ l, finrank ℚ F.1 = d * j := fun F hF => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨_, power_class_count_bound.finite_dimensional_adjoin_and_rank_bound hl (hθ i),
        by rw [power_class_count_bound.finrank_power_subfield hl (hθ i), hd]⟩
  have hsub : ∀ j, ((T.filter fun F : Subfields_1 => finrank ℚ F.1 / d = j).card : ℝ) ≤
      C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    intro j
    obtain ⟨hfin, hle⟩ := integral_series_of_derivative_unit (d * j) g (l * m) (Nat.mul_pos hl hm)
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨h_le_5388, h_le_4490⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    refine ⟨?_, ?_⟩
    · obtain ⟨k, -, hk⟩ := exists_weighted_homogeneous_monic_relation F h_le_5388
      rw [hk, Nat.mul_div_cancel_left _ h_loc_9470] at h_le_4490
      rw [hk, h_le_4490]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h_le_5388
      exact power_class_count_bound.prime_dvd_discr_imp_dvd_exponent root hl (hz i).1 (hz i).2 hD (hθ i)
  have hmaps : (T : Set Subfields_1).MapsTo (fun F : Subfields_1 => finrank ℚ F.1 / d)
      (Finset.range (l + 1)) := by
    intro F hF
    obtain ⟨k, hk, h_irred_35⟩ := exists_weighted_homogeneous_monic_relation F (Finset.mem_coe.1 hF)
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [h_irred_35, Nat.mul_div_cancel_left _ h_loc_9470]
    omega
  have hT : (T.card : ℝ) ≤ ∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hsub j
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h_loc_20308 : (l : ℝ) ^ ε ≤ l := power_class_count_bound.rpow_inv_succ_le_self level_ne_one g
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := by exact_mod_cast hcard
  calc (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := h1
    _ ≤ (∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε) * (l : ℝ) ^ l := by gcongr
    _ = (l : ℝ) ^ l * (l : ℝ) ^ ε * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) *
        (m : ℝ) ^ ε := by
      rw [← Finset.sum_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ ≤ (l : ℝ) ^ l * l * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) * (m : ℝ) ^ ε := by gcongr
    _ = (iterated_complexity_bound C d l g : ℝ) * (m : ℝ) ^ ε := by
      simp [iterated_complexity_bound]

end ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition

end

end
