import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M40155

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace finite_nat_result

variable {S K : Type} [CommRing S] [CommRing K] {g : ℕ}

theorem tensor_map_left_injective (ρ : S →+* K) (hρ : Function.Injective ρ) {x y : S⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : K⸨X⸩ => z.coeff n) h
  simpa using this

def map_cell_measure (ρ : S →+* K) : S⸨X⸩ →+ K⸨X⸩ where
  toFun x := x.map ρ
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem map_smul' (ρ : S →+* K) (a : S) (x : S⸨X⸩) : (a • x).map ρ = ρ a • x.map ρ := by
  ext n
  simp [HahnSeries.coeff_smul]

theorem map_finsum_smul_laurent_series (ρ : S →+* K) (hρ : Function.Injective ρ) (b : ℕ → S) (F : ℕ → S⸨X⸩) :
    (∑ᶠ l, b l • F l).map ρ = ∑ᶠ l, ρ (b l) • (F l).map ρ := by
  have h_loc_24996 : (fun l => ρ (b l) • (F l).map ρ) = fun l => map_cell_measure ρ (b l • F l) := by
    funext l
    simp [map_cell_measure, map_smul']
  rw [h_loc_24996]
  show map_cell_measure ρ _ = _
  by_cases hfin : (Function.support fun l => b l • F l).Finite
  · exact (map_cell_measure ρ).map_finsum hfin
  · have hs : (Function.support fun l => map_cell_measure ρ (b l • F l)) =
        Function.support fun l => b l • F l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      constructor
      · intro h h0
        apply h
        rw [h0]
        exact map_zero _
      · intro h h0
        apply h
        apply tensor_map_left_injective ρ hρ
        rw [show (b l • F l).map ρ = map_cell_measure ρ (b l • F l) from rfl, h0]
        exact (map_zero (map_cell_measure ρ)).symm
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (by rwa [hs])]
    exact map_zero _

theorem ten_variable_degree_induction (block_diagonal_adjoint : absolute_polynomial_bound) (ρ : S →+* K) (hρ : Function.Injective ρ) (C₀ : FixedPairDecomposition S g)
    (hC₀ : C₀.theta_value_entry_nonvanishing) (w : S⸨X⸩) (hw : w.map ρ ∈ (C₀.map ρ).ring) : w ∈ C₀.ring := by
  have hB := block_diagonal_adjoint S g C₀ hC₀
  have hV : (C₀.map ρ).theta_value_entry_nonvanishing := (hB.2.2.2.2.2.1 K ρ).1
  have h1 := ((block_diagonal_adjoint K g (C₀.map ρ) hV).1 (w.map ρ)).1 hw
  refine (hB.1 w).2 (tensor_map_left_injective ρ hρ ?_)
  rw [map_finsum_smul_laurent_series ρ hρ]
  exact h1

theorem two_mul_dvd_small (hg : 0 < g) : 2 * g ∣ small g := by
  unfold small
  apply Nat.dvd_factorial (by omega)
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

end finite_nat_result

theorem finite_nat_result : consistency_condition := by
  intro cells
  have cl := cells.specializes_to_endomorphism_polynomial.submodule_eq_2
  have definable_coordinate_bounds := cells.specializes_to_endomorphism_polynomial.root
  have block_diagonal_adjoint := cells.specializes_to_endomorphism_polynomial.core_identity_2
  intro K _ g C D μ Φ hg hiso hD
  classical
  have hsymm : has_unit_multiplier μ⁻¹ Φ.symm := (((cl K).2 μ).2 Φ hiso.1).1
  have h_loc_20768 : ∀ m < -((2 * g : ℕ) : ℤ),
      (HahnSeries.single (-((2 * g : ℕ) : ℤ)) (1 : K)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hz := hsymm (-((2 * g : ℕ) : ℤ)) _ h_loc_20768
  set z : K⸨X⸩ := Φ.symm (HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1) with h_arg_1171
  refine ⟨(Finset.range (2 * g + 1)).image (fun l : ℕ => z.coeff (-(l : ℤ))), ?_⟩
  intro S _ ρ C₀ D₀ μ₀ hρ hT h_loc_18716 hC₀ h_loc_8654 hC hD' hμ
  subst hC hD'
  have hB := block_diagonal_adjoint S g C₀ hC₀
  have hBD := block_diagonal_adjoint S g D₀ h_loc_8654
  have h_loc_14091 : (C₀.map ρ).theta_value_entry_nonvanishing := (hB.2.2.2.2.2.1 K ρ).1
  have h_mem_1337 : z ∈ (C₀.map ρ).ring := by
    have h1 : (D₀.map ρ).f (2 * g) ∈ (D₀.map ρ).ring := Algebra.subset_adjoin ⟨2 * g, rfl⟩
    rw [← hiso.2] at h1
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h1
    have hxe' : Φ x = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
      rw [← hD]
      simpa using hxe
    have : z = x := by
      rw [h_arg_1171, ← hxe', AlgEquiv.symm_apply_apply]
    rw [this]
    exact hx
  have combine_arithmetic_bounds : ∀ l : ℕ, z.coeff (-(l : ℤ)) ∈ Set.range ρ := by
    intro l
    by_cases hl : l ≤ 2 * g
    · exact hT (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩))
    · have h0 : z.coeff (-(l : ℤ)) = 0 := (hz.1 _ (by push_cast; omega))
      exact ⟨0, by rw [h0, map_zero]⟩
  let a : ℕ → S := fun l => (combine_arithmetic_bounds l).choose
  have ha : ∀ l, ρ (a l) = z.coeff (-(l : ℤ)) := fun l => (combine_arithmetic_bounds l).choose_spec
  let z₀ : S⸨X⸩ := ∑ᶠ l, a l • C₀.f l
  have h_loc_17131 : z₀.map ρ = z := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := ((block_diagonal_adjoint K g _ h_loc_14091).1 z).1 h_mem_1337
    calc z₀.map ρ = ∑ᶠ l, ρ (a l) • (C₀.f l).map ρ := finite_nat_result.map_finsum_smul_laurent_series ρ hρ _ _
      _ = ∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) • (C₀.map ρ).f l := by simp only [ha]; rfl
      _ = z := parabolic_lie_automorphism_exp_of_nilpotent_ad.symm
  have h_loc_17709 : ∀ n, ρ (z₀.coeff n) = z.coeff n := by
    intro n
    rw [← h_loc_17131]
    simp
  have h_mem_403 : z₀ ∈ C₀.ring :=
    finite_nat_result.ten_variable_degree_induction block_diagonal_adjoint ρ hρ C₀ hC₀ z₀ (by rw [h_loc_17131]; exact h_mem_1337)
  have h_loc_10900 : Units.map (ρ : S →* K) μ₀ = μ := Units.ext (by simpa using hμ)
  have h_loc_1999 : ρ ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) := by
    rw [← h_loc_10900, ← map_zpow]
    rfl
  have hunit :
      ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * ((μ⁻¹ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  let y₀ : S⸨X⸩ := ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) • z₀
  have h_loc_7008 : ∀ n, ρ (y₀.coeff n) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * z.coeff n := by
    intro n
    simp only [y₀, HahnSeries.coeff_smul, smul_eq_mul, map_mul, h_loc_1999, h_loc_17709]
  have h_monic_17 : laurent_series_condition (2 * g) y₀ := by
    constructor
    · apply hρ
      rw [h_loc_7008, hz.2, HahnSeries.coeff_single_same, mul_one, hunit, map_one]
    · intro n hn
      apply hρ
      rw [h_loc_7008, hz.1 n hn, mul_zero, map_zero]
  have h2g : IsUnit (((2 * g : ℕ)) : S) := by
    obtain ⟨c, hc⟩ := finite_nat_result.two_mul_dvd_small hg
    rw [hc, Nat.cast_mul] at h_loc_18716
    exact isUnit_of_mul_isUnit_left h_loc_18716
  obtain ⟨Ψ, ⟨hΨ, h_arg_1823⟩, -⟩ := definable_coordinate_bounds S (2 * g) y₀ (by omega) h2g h_monic_17
  obtain ⟨Λ, hΛ, h_cont_85⟩ := ((cl S).2 μ₀).1
  have h_mem_2415 : has_unit_multiplier μ₀ (Ψ.trans Λ) := by
    have := (((cl S).2 1).2 Ψ hΨ).2.1 μ₀ Λ hΛ
    rwa [one_mul] at this
  have h_loc_9583 : z₀ = (((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ)⁻¹ : Sˣ) : S) • y₀ := by
    simp only [y₀, smul_smul, Units.inv_mul, one_smul]
  have h_loc_6970 : (Ψ.trans Λ) z₀ = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [AlgEquiv.trans_apply, h_loc_9583, series_equiv_map_smul, h_arg_1823, series_equiv_map_smul]
    ext n
    rw [HahnSeries.coeff_smul, h_cont_85, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      simp
    · simp
  obtain ⟨Φ', h_analytic_55, h_arg_4616⟩ := (((cl S).2 μ₀).2 (Ψ.trans Λ) h_mem_2415).2.2.1 K ρ
  rw [h_loc_10900] at h_analytic_55
  have h_loc_6502 : Φ' z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [← h_loc_17131, h_arg_4616, h_loc_6970]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h_loc_665 : Φ z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [h_arg_1171, AlgEquiv.apply_symm_apply]
  obtain ⟨Λ', h_loc_20888, h_arg_13982⟩ := ((cl K).2 μ⁻¹).1
  have hA : has_unit_multiplier 1 (Φ.trans Λ') := by
    have := (((cl K).2 μ).2 Φ hiso.1).2.1 μ⁻¹ Λ' h_loc_20888
    rwa [mul_inv_cancel] at this
  have hA' : has_unit_multiplier 1 (Φ'.trans Λ') := by
    have := (((cl K).2 μ).2 Φ' h_analytic_55).2.1 μ⁻¹ Λ' h_loc_20888
    rwa [mul_inv_cancel] at this
  let intermediate_field_data_2 : K⸨X⸩ := ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) • z
  have h_loc_9152 : laurent_series_condition (2 * g) intermediate_field_data_2 := by
    constructor
    · simp only [intermediate_field_data_2, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.2, HahnSeries.coeff_single_same, mul_one, hunit]
    · intro n hn
      simp only [intermediate_field_data_2, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.1 n hn, mul_zero]
  have h_loc_4546 : IsUnit (((2 * g : ℕ)) : K) := by
    have := h2g.map ρ
    rwa [map_natCast] at this
  have aev_102 : ∀ F : K⸨X⸩ ≃ₐ[K] K⸨X⸩, F z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 →
      (F.trans Λ') intermediate_field_data_2 = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    intro F hF
    rw [AlgEquiv.trans_apply, series_equiv_map_smul, hF, series_equiv_map_smul]
    ext n
    rw [HahnSeries.coeff_smul, h_arg_13982, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, mul_one]
      exact hunit
    · simp
  obtain ⟨h_loc_7724, -, huniq⟩ := definable_coordinate_bounds K (2 * g) intermediate_field_data_2 (by omega) h_loc_4546 h_loc_9152
  have hAB : Φ.trans Λ' = Φ'.trans Λ' :=
    (huniq _ ⟨hA, aev_102 Φ h_loc_665⟩).trans (huniq _ ⟨hA', aev_102 Φ' h_loc_6502⟩).symm
  have h_loc_1929 : Φ' = Φ := by
    refine AlgEquiv.ext fun x => ?_
    apply Λ'.injective
    have := congrArg (fun F : K⸨X⸩ ≃ₐ[K] K⸨X⸩ => F x) hAB
    simpa using this.symm
  refine ⟨Ψ.trans Λ, h_mem_2415, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    apply finite_nat_result.ten_variable_degree_induction block_diagonal_adjoint ρ hρ D₀ h_loc_8654
    show ((Ψ.trans Λ) x).map ρ ∈ _
    rw [← h_arg_4616, h_loc_1929, ← hiso.2]
    exact Subalgebra.mem_map.2 ⟨x.map ρ, (hB.2.2.2.2.2.1 K ρ).2.2.2.1 x hx, rfl⟩
  · intro hy
    refine Subalgebra.mem_map.2 ⟨(Ψ.trans Λ).symm y, ?_, by simp⟩
    apply finite_nat_result.ten_variable_degree_induction block_diagonal_adjoint ρ hρ C₀ hC₀
    have h1 : Φ (((Ψ.trans Λ).symm y).map ρ) = y.map ρ := by
      rw [← h_loc_1929, h_arg_4616, AlgEquiv.apply_symm_apply]
    have h2 : y.map ρ ∈ (C₀.map ρ).ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) := by
      rw [hiso.2]
      exact (hBD.2.2.2.2.2.1 K ρ).2.2.2.1 y hy
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h2
    have h3 : ((Ψ.trans Λ).symm y).map ρ = x := by
      apply Φ.injective
      rw [h1]
      simpa using hxe.symm
    rw [h3]
    exact hx

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
