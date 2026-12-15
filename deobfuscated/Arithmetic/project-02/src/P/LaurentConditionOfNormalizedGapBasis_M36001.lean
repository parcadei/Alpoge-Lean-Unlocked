import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open w_arith.PolynomialLinearAlgebra_1.Genus_1

variable {R : Type} [CommRing R]

private def series_coefficient_ideal (J : Ideal R) : Ideal R⸨X⸩ where
  carrier := {y | BoundedFiltration (J : Set R) y}
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact J.add_mem (hx n) (hy n)
  zero_mem' n := by simp
  smul_mem' c y hy n := by
    rw [smul_eq_mul, HahnSeries.coeff_mul]
    exact J.sum_mem fun _ _ => J.mul_mem_left _ (hy _)

private theorem mem_series_ideal_iff_bounded_filtration {J : Ideal R} {y : R⸨X⸩} : y ∈ series_coefficient_ideal J ↔ BoundedFiltration (J : Set R) y :=
  Iff.rfl

private theorem mul_mem_product_series_ideal {I J : Ideal R} {x y : R⸨X⸩} (hx : x ∈ series_coefficient_ideal I)
    (hy : y ∈ series_coefficient_ideal J) : x * y ∈ series_coefficient_ideal (I * J) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_mul (hx _) (hy _)

private theorem finite_nonzero_neg_coeff (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem finsum_mem_ideal {ι : Type*} {J : Ideal R} {f : ι → R} (hf : ∀ i, f i ∈ J) :
    ∑ᶠ i, f i ∈ J := by
  classical
  rw [finsum_def]
  split_ifs
  · exact J.sum_mem fun i _ => hf _
  · exact J.zero_mem

variable {g : ℕ}

private theorem finite_support_negative_coeff_mul_3 (C : FixedPairDecomposition R g) (i : ℕ) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))).Finite :=
  (finite_nonzero_neg_coeff y).subset fun _ hl => left_ne_zero_of_mul hl

private theorem dual_coordinate_add (C : FixedPairDecomposition R g) (i : ℕ) (x y : R⸨X⸩) :
    C.conjugate_dual_list_criterion i (x + y) = C.conjugate_dual_list_criterion i x + C.conjugate_dual_list_criterion i y := by
  unfold FixedPairDecomposition.conjugate_dual_list_criterion
  simp only [HahnSeries.coeff_add, add_mul]
  rw [finsum_add_distrib (finite_support_negative_coeff_mul_3 C i x) (finite_support_negative_coeff_mul_3 C i y)]
  ring

private theorem dual_list_smul (C : FixedPairDecomposition R g) (i : ℕ) (a : R) (y : R⸨X⸩) :
    C.conjugate_dual_list_criterion i (a • y) = a * C.conjugate_dual_list_criterion i y := by
  unfold FixedPairDecomposition.conjugate_dual_list_criterion
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [← mul_finsum' _ _ (finite_support_negative_coeff_mul_3 C i y)]
  ring

private theorem gap_coordinate_mem_ideal (C : FixedPairDecomposition R g) (i : ℕ) {J : Ideal R} {y : R⸨X⸩} (hy : BoundedFiltration (J : Set R) y) :
    C.conjugate_dual_list_criterion i y ∈ J := by
  unfold FixedPairDecomposition.conjugate_dual_list_criterion
  exact J.sub_mem (hy _) (finsum_mem_ideal fun _ => J.mul_mem_right _ (hy _))

private def laurent_coordinate_hom (C : FixedPairDecomposition R g) (i : ℕ) : R⸨X⸩ →+ R :=
  AddMonoidHom.mk' (C.conjugate_dual_list_criterion i) (dual_coordinate_add C i)

private theorem is_unit_double_genus (hg : 0 < g) (h : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hd : 2 * g ∣ small g :=
    Nat.dvd_factorial (by omega) ((by omega : 2 * g ≤ 4 * g + 2).trans (Nat.le_self_pow (by norm_num) _))
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) h

private theorem gap_basis_coeff_eq_zero (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) {h : ℕ} (hh : h < 2 * g) {n : ℤ}
    (hn : n ≤ -(2 * g : ℕ)) : (C.f h).coeff n = 0 := by
  by_cases weight_difference_bound : h ∈ C.card_mul_error_le
  · rw [hC.zero h weight_difference_bound]
    simp
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.card_mul_error_le := fun hi => by
    have := (hC.range i hi).2
    omega
  rw [hC.exists_optimal_coeff_minor h weight_difference_bound i hi, ite_eq_right_iff.2 fun e => absurd e (by omega)]

private theorem laurent_condition_of_normalized_gap_basis_1 (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing)
    (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (b : Fin (2 * g) → R) : laurent_series_condition (2 * g) (C.fif_100 b) := by
  have hsum : ∀ n ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun h _ => by
      rw [HahnSeries.coeff_smul, gap_basis_coeff_eq_zero C hC h.2 hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [FixedPairDecomposition.fif_100, HahnSeries.coeff_add, hsum _ le_rfl, h2g, HahnSeries.coeff_single_same, add_zero]
  · rw [FixedPairDecomposition.fif_100, HahnSeries.coeff_add, hsum _ hn.le, h2g, HahnSeries.coeff_single_of_ne hn.ne, add_zero]

private theorem family_sub_monomial_mem_series_ideal (C : FixedPairDecomposition R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) :
    C.fif_100 b - single (-(2 * g : ℕ) : ℤ) 1 ∈ series_coefficient_ideal I := by
  rw [mem_series_ideal_iff_bounded_filtration]
  intro n
  rw [FixedPairDecomposition.fif_100, h2g, add_sub_cancel_left, HahnSeries.coeff_sum]
  exact I.sum_mem fun h _ => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)

private theorem family_congruence_of_unit_multiplier (hS : BoundedPolynomialPresentation) (C : FixedPairDecomposition R g) (hg : 0 < g)
    (h_loc_18716 : IsUnit (small g : R)) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) {I : Ideal R}
    {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier 1 Φ)
    (hlo_115 : Φ (C.fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1) (y : R⸨X⸩) : Φ y - y ∈ series_coefficient_ideal I := by
  classical
  set ρ := Ideal.Quotient.mk I
  obtain ⟨Φ', h_analytic_55, h_arg_2406⟩ := (((hS.submodule_eq_2 R).2 1).2 Φ hΦ).2.2.1 (R ⧸ I) ρ
  rw [map_one] at h_analytic_55
  have h_loc_6107 : (single (-(2 * g : ℕ) : ℤ) (1 : R)).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hy0 : (C.fif_100 b).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← h_loc_6107]
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using family_sub_monomial_mem_series_ideal C h2g hb n)
  have hmonic : laurent_series_condition (2 * g) ((C.fif_100 b).map ρ) := by
    rw [hy0]
    refine ⟨HahnSeries.coeff_single_same _ _, fun n hn => HahnSeries.coeff_single_of_ne hn.ne⟩
  have hunit : IsUnit ((2 * g : ℕ) : R ⧸ I) := by
    have := (is_unit_double_genus hg h_loc_18716).map ρ
    rwa [map_natCast] at this
  have hrefl : Φ' = AlgEquiv.refl :=
    (hS.root (R ⧸ I) (2 * g) ((C.fif_100 b).map ρ) (by omega) hunit hmonic).unique
      ⟨h_analytic_55, by rw [h_arg_2406, hlo_115, h_loc_6107]⟩ ⟨(hS.submodule_eq_2 (R ⧸ I)).1, hy0⟩
  have is_unit_of_matrix_base_change : (Φ y).map ρ = y.map ρ := by rw [← h_arg_2406, hrefl]; rfl
  intro n
  have := congrArg (fun z : (R ⧸ I)⸨X⸩ => z.coeff n) is_unit_of_matrix_base_change
  simp only [HahnSeries.map_coeff] at this
  simpa [HahnSeries.coeff_sub] using Ideal.Quotient.eq.1 this

private theorem is_unit_laurent_functional (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : ∀ y, Φ y - y ∈ series_coefficient_ideal I) : IsUnit (C.laurent_finite_functional Φ C.card_mul_error_le) := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hinf : {n : ℕ | n ∉ C.card_mul_error_le}.Infinite := C.card_mul_error_le.finite_toSet.infinite_compl
  have dif_105 : ρ (C.laurent_finite_functional Φ C.card_mul_error_le) = ρ 1 := by
    unfold FixedPairDecomposition.laurent_finite_functional
    rw [RingHom.map_det, map_one, ← Matrix.det_one (n := Fin g) (R := R ⧸ I)]
    congr 1
    ext a a'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have hm0 := hΦ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a)) (-(Nat.nth (· ∉ C.card_mul_error_le) a' : ℤ))
    rw [HahnSeries.coeff_sub] at hm0
    have hm := Ideal.Quotient.eq.2 hm0
    rw [hm, hC.exists_optimal_coeff_minor _ (Nat.nth_mem_of_infinite hinf a) _ (Nat.nth_mem_of_infinite hinf a')]
    by_cases h : a = a'
    · subst h
      simp
    · have eva_108 : Nat.nth (· ∉ C.card_mul_error_le) a' ≠ Nat.nth (· ∉ C.card_mul_error_le) a :=
        fun e => h (Fin.ext (Nat.nth_injective hinf e).symm)
      simp [eva_108, h]
  have hmem : C.laurent_finite_functional Φ C.card_mul_error_le - 1 ∈ Ideal.jacobson ⊥ := hI (Ideal.Quotient.eq.1 dif_105)
  simpa using Ideal.mem_jacobson_bot.1 hmem 1

private theorem coeff_congr_of_ordered_family_iso (hS : BoundedPolynomialPresentation) (C C' : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing)
    (h_loc_11985 : C'.card_mul_error_le = C.card_mul_error_le) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.OrderedFamilyIso C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ series_coefficient_ideal I) (j : ℕ) (w : ℤ) : C'.c j w - C.c j w ∈ I := by
  classical
  set ρ := Ideal.Quotient.mk I
  have is_unit_of_matrix_base_change : ∀ y : R⸨X⸩, (Φ y).map ρ = y.map ρ := fun y => by
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using hΦ y n)
  obtain ⟨hvalid, -, -, -, h_arg_6116⟩ := (hS.core_identity_2 R g C hC).2.2.2.2.2.1 (R ⧸ I) ρ
  have hvalid' := ((hS.core_identity_2 R g C' hC').2.2.2.2.2.1 (R ⧸ I) ρ).1
  have h_loc_2973 : has_unit_multiplier (Units.map (ρ : R →* R ⧸ I) 1) AlgEquiv.refl := by
    rw [map_one]
    exact (hS.submodule_eq_2 (R ⧸ I)).1
  have h_loc_16034 := (h_arg_6116 C' 1 Φ AlgEquiv.refl hC' hiso h_loc_2973 fun y => (is_unit_of_matrix_base_change y).symm).2
  have h_loc_11845 : (C'.map ρ).ring = (C.map ρ).ring := by
    rw [← h_loc_16034]
    ext z
    simp
  have heq := (hS.core_identity_2 (R ⧸ I) g (C.map ρ) hvalid).2.2.1 (C'.map ρ) hvalid'
    (by simp only [FixedPairDecomposition.map, h_loc_11985]) h_loc_11845
  have := congrArg (fun D : FixedPairDecomposition (R ⧸ I) g => (D.f j).coeff (w - j)) heq
  simp only [FixedPairDecomposition.map, HahnSeries.map_coeff] at this
  exact Ideal.Quotient.eq.1 this

private theorem laurent_transform_congruence (hS : BoundedPolynomialPresentation) (C : FixedPairDecomposition R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier 1 Φ)
    (h_loc_6656 : ∀ y, Φ y - y ∈ series_coefficient_ideal I) (hlo_115 : Φ (C.fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1) :
    (2 * g : ℕ) • (Φ (single 1 1) - single 1 1) - single (2 * g + 1 : ℤ) 1 * ∑ h, b h • C.f h ∈
      series_coefficient_ideal (I ^ 2) := by
  set ε := Φ (single 1 1) - single 1 1
  set B := ∑ h, b h • C.f h
  set exists_continuous_polynomial_divided_difference := LaurentSeries.derivative R (single (-(2 * g : ℕ) : ℤ) (1 : R))
  have hy0 : C.fif_100 b = single (-(2 * g : ℕ) : ℤ) 1 + B := by rw [FixedPairDecomposition.fif_100, h2g]
  have int_109 := ((((hS.submodule_eq_2 R).2 1).2 Φ hΦ).2.2.2 I (h_loc_6656 (single 1 1)) (C.fif_100 b)).2
  rw [hlo_115, hy0, map_add] at int_109
  have hB : B ∈ series_coefficient_ideal I := (series_coefficient_ideal I).sum_mem fun h _ n => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)
  have hB' : LaurentSeries.derivative R B ∈ series_coefficient_ideal I := fun n => by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
    exact zsmul_mem (hB _) _
  have h_le_7505 : ε * LaurentSeries.derivative R B ∈ series_coefficient_ideal (I ^ 2) := by
    rw [sq]
    exact mul_mem_product_series_ideal (h_loc_6656 _) hB'
  have module_condition_of_valuation_and_aut : single (2 * g + 1 : ℤ) 1 * exists_continuous_polynomial_divided_difference = -((2 * g : ℕ) : R⸨X⸩) := by
    rw [← HahnSeries.single_zero_natCast, ← HahnSeries.single_neg]
    simp only [exists_continuous_polynomial_divided_difference, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
      HahnSeries.single_mul_single, Ring.choose_one_right, one_mul]
    congr 1
    · congr 1
      push_cast
      ring
    · simp
  have key : (2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * B =
      single (2 * g + 1 : ℤ) 1 * (single (-(2 * g : ℕ) : ℤ) 1 - (single (-(2 * g : ℕ) : ℤ) 1 + B) -
        ε * (exists_continuous_polynomial_divided_difference + LaurentSeries.derivative R B)) + single (2 * g + 1 : ℤ) 1 * (ε * LaurentSeries.derivative R B) := by
    rw [nsmul_eq_mul]
    linear_combination ε * module_condition_of_valuation_and_aut
  rw [key]
  exact (series_coefficient_ideal (I ^ 2)).add_mem ((series_coefficient_ideal (I ^ 2)).mul_mem_left _ int_109)
    ((series_coefficient_ideal (I ^ 2)).mul_mem_left _ h_le_7505)

private theorem ordered_family_coeff_congruence (hS : BoundedPolynomialPresentation) (C C' : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing)
    (h_loc_11985 : C'.card_mul_error_le = C.card_mul_error_le) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.OrderedFamilyIso C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ series_coefficient_ideal I) (k : ℕ) :
    (C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) - C.conjugate_dual_list_criterion C.top (Φ (C.f k) - C.f k) ∈
      I ^ 2 := by
  set t := C.top
  set y := Φ (C.f k)
  have hfin : ∀ (x : R⸨X⸩) (e : ℕ → R), (Function.support fun l : ℕ => x.coeff (-(l : ℤ)) * e l).Finite :=
    fun x e => (finite_nonzero_neg_coeff x).subset fun l hl => left_ne_zero_of_mul hl
  have hy : y ∈ C'.ring := by
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := ((hS.core_identity_2 R g C' hC').1 y).1 hy
  have h_loc_16179 : y.coeff (-(t : ℤ)) = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    have hs : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • C'.f l).Finite :=
      (finite_nonzero_neg_coeff y).subset fun l hl h0 => hl (by simp only [h0, zero_smul])
    have := (HahnSeries.coeff.addMonoidHom (R := R) (-(t : ℤ))).map_finsum hs
    simp only [HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [← this, ← parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have hA : ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) = (C'.f k).coeff (-(t : ℤ)) := by
    rw [finsum_eq_single _ k]
    · by_cases hk : k ∈ C.card_mul_error_le
      · simp [hC.zero k hk, hC'.zero k (h_loc_11985 ▸ hk)]
      · simp [hC.exists_optimal_coeff_minor k hk k hk]
    · intro l hl
      by_cases hlg : l ∈ C.card_mul_error_le
      · simp [hC'.zero l (h_loc_11985 ▸ hlg)]
      by_cases hk : k ∈ C.card_mul_error_le
      · simp [hC.zero k hk]
      · simp [hC.exists_optimal_coeff_minor k hk l hlg, hl]
  have hdiff : ∀ l : ℕ, (C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ)) ∈ I := fun l => by
    have := coeff_congr_of_ordered_family_iso hS C C' hC hC' h_loc_11985 hiso hΦ l ((l : ℤ) - t)
    simpa only [FixedPairDecomposition.c, sub_sub_cancel_left] using this
  have h1 : ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) =
      ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) +
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_add_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by rw [HahnSeries.coeff_sub]; ring
  have h2 : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) =
      ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) -
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_sub_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by ring
  have hmem : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) *
      ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) ∈ I ^ 2 :=
    finsum_mem_ideal fun l => by
      rw [sq]
      exact Ideal.mul_mem_mul (hΦ (C.f k) _) (hdiff l)
  have hE : (C'.f k).coeff (-(t : ℤ)) - (C.f k).coeff (-(t : ℤ)) - C.conjugate_dual_list_criterion t (y - C.f k) =
      -∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) := by
    unfold FixedPairDecomposition.conjugate_dual_list_criterion
    rw [HahnSeries.coeff_sub]
    linear_combination (-1 : R) * h_loc_16179 - h1 - hA + h2
  rw [hE]
  exact (I ^ 2).neg_mem hmem

theorem ideal_absolute_value_condition : absolute_value_valuation_property := by
  intro hS R _ g C I b hg h_loc_18716 hC h2g hI h_loc_14671 h_arg_11575
  obtain ⟨Φ, ⟨hΦ, hlo_115⟩, -⟩ :=
    hS.root R (2 * g) (C.fif_100 b) (by omega) (is_unit_double_genus hg h_loc_18716) (laurent_condition_of_normalized_gap_basis_1 C hC h2g b)
  have h_loc_6656 := family_congruence_of_unit_multiplier hS C hg h_loc_18716 h2g h_loc_14671 hΦ hlo_115
  obtain ⟨C', hC', h_loc_11985, hiso⟩ :=
    (hS.move R g C 1 Φ C.card_mul_error_le hC hΦ ⟨hC.card, hC.range⟩).1 (is_unit_laurent_functional C hC hI h_loc_6656)
  refine ⟨C', ⟨h_arg_11575, hC', h_loc_11985, Φ, hiso, hlo_115⟩, coeff_congr_of_ordered_family_iso hS C C' hC hC' h_loc_11985 hiso h_loc_6656, ?_⟩
  intro h _
  have htop : C'.top = C.top := by simp only [FixedPairDecomposition.top, h_loc_11985]
  set k := C.top + 2 * g - h
  set P := laurent_coordinate_hom C C.top
  set ε := Φ (single 1 1) - single 1 1
  set d := LaurentSeries.derivative R (C.f k)
  have h1 := ordered_family_coeff_congruence hS C C' hC hC' h_loc_11985 hiso h_loc_6656 k
  have h2 := laurent_transform_congruence hS C h2g h_loc_14671 hΦ h_loc_6656 hlo_115
  have h3 : P (Φ (C.f k) - C.f k - ε * d) ∈ I ^ 2 :=
    gap_coordinate_mem_ideal C C.top ((((hS.submodule_eq_2 R).2 1).2 Φ hΦ).2.2.2 I (h_loc_6656 (single 1 1)) (C.f k)).2
  have h4 : P (((2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * ∑ h', b h' • C.f h') * d) ∈ I ^ 2 :=
    gap_coordinate_mem_ideal C C.top ((series_coefficient_ideal (I ^ 2)).mul_mem_right d h2)
  have h5 : P (single (2 * g + 1 : ℤ) 1 * (∑ h', b h' • C.f h') * d) =
      ∑ h', b h' * C.conjugate_dual_list_criterion C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) := by
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [show single (2 * g + 1 : ℤ) 1 * (b h' • C.f h'.1) * d =
        b h' • (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) by
      rw [laurent_series_smul_eq_mul, laurent_series_smul_eq_mul]; ring]
    exact dual_list_smul C C.top _ _
  rw [sub_mul, map_sub, smul_mul_assoc, map_nsmul, h5] at h4
  rw [map_sub] at h3
  have hP : ∀ y, P y = C.conjugate_dual_list_criterion C.top y := fun _ => rfl
  simp only [hP] at h1 h3 h4
  unfold FixedPairDecomposition.alg_hom_eq_of_separable_pow
  rw [htop]
  have key : ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ))) -
      ∑ h', b h' * C.conjugate_dual_list_criterion C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) =
      ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) -
        C.conjugate_dual_list_criterion C.top (Φ (C.f k) - C.f k)) +
      ((2 * g : ℕ) : R) * (C.conjugate_dual_list_criterion C.top (Φ (C.f k) - C.f k) - C.conjugate_dual_list_criterion C.top (ε * d)) +
      ((2 * g : ℕ) • C.conjugate_dual_list_criterion C.top (ε * d) -
        ∑ h', b h' * C.conjugate_dual_list_criterion C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d)) := by
    rw [nsmul_eq_mul]
    ring
  rw [key]
  exact (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_left _ h1) ((I ^ 2).mul_mem_left _ h3)) h4

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
