import P.ModelLiftingPrinciples_M49747

noncomputable section

open NumberField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
open Genus_1 Genus_1.OppositeUnipotentFactorization

theorem valuation_absolute_value_bound : absolute_height_condition_16 := by
  intro h_loc_8750 h_loc_5469 F E _ _ _ _ g m A v w ι μ η hg hm h_loc_11985 wed_100 hdisc mat_106 hint
  obtain ⟨Ψ, J, y, z, h_arg_14711, hchain, com_102, h_loc_7251⟩ := h_loc_8750 F E g A w.1 ι μ hg h_loc_11985 hdisc
  obtain ⟨B, O, hB, h_loc_21923, hnorm, has_deriv_at_radial_eval, exh_100⟩ := h_loc_5469 E w
  obtain ⟨-, -, -, -, h_loc_1835, h_mem_2367, hint'⟩ := h_loc_7251
  have h_mem_824 : y ∈ B := (hB y).2 ⟨1, h_loc_1835⟩
  have h_loc_14058 : z ∈ B := (hB z).2 ⟨1, h_mem_2367⟩
  have filter_le_at_top : Algebra.adjoin E {y} ≤ B := Algebra.adjoin_le (by simpa using h_mem_824)
  have h_le_172 : Algebra.adjoin E {y, z} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact h_mem_824
    · exact h_loc_14058)
  have h_loc_16754 : ∀ a : A, ι a ∈ B := by
    intro a
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι a) (Algebra.subset_adjoin ⟨a, rfl⟩)
    refine hnorm (ι a) ?_ ⟨c, filter_le_at_top hc, hc0, h_le_172 hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion filter_le_at_top).toRingHom (RingHom.id _) rfl hi
  have h_loc_20219 : ∀ a : F, Ψ (algebraMap F F⸨X⸩ a) = HahnSeries.C (algebraMap F E a) := by
    intro a
    have h1 := h_arg_14711 ⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩
    have h2 : (⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩ : A) = algebraMap F A a := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have h_loc_4572 : ∀ (e : E) (n : ℤ), (HahnSeries.C e : E⸨X⸩).coeff n = if n = 0 then e else 0 := by
    intro e n
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have h_loc_12522 : ∀ a, algebraMap F F⸨X⸩ a ∈ O.comap Ψ ↔ v a ≤ 1 := by
    intro a
    rw [ValuationSubring.mem_comap, h_loc_20219, ← wed_100 a]
    have hCB : (HahnSeries.C (algebraMap F E a) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E a), fun n => ?_⟩
      simp only [Set.mem_ofPred_eq, h_loc_4572]
      split_ifs
      · exact le_rfl
      · simp
    rw [h_loc_21923 _ hCB]
    constructor
    · intro h
      simpa [h_loc_4572] using h 0
    · intro h n
      simp only [Set.mem_ofPred_eq, h_loc_4572]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) h_loc_12522
  have h_mem_669 : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro a ha
      show Ψ a ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show a = ((⟨a, ha⟩ : A) : F⸨X⸩) from rfl, h_arg_14711]
      exact Subfield.subset_closure (h_loc_16754 _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have h_mem_2459 : Ψ q * J ∈ O := by
    have h := exh_100 (Ψ u) (h_mem_669 u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
  have h_loc_7972 : ∀ x ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1),
      Ψ x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, h_arg_14711]
      exact has_deriv_at_radial_eval _ (h_loc_16754 _)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact B.add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, h_arg_14711]
      exact B.mul_mem (h_loc_16754 a) hx
  have h_loc_24806 : Ψ η * J ^ m ∈ B := h_loc_7972 η mat_106.2
  have h_loc_11310 : Ψ η * J ^ m ∈ O := by
    by_cases tan_101 : q = 0
    · have h0 : (O.comap Ψ).valuation η = 0 := by
        apply le_antisymm _ zero_le
        simpa [tan_101, zero_pow hm.ne'] using hle
      rw [Valuation.zero_iff] at h0
      simp [h0]
    · have h_le_85 : (O.comap Ψ).valuation q ^ m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 tan_101)
      have height_ratio_le : η / q ^ m ∈ O.comap Ψ := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
        exact (div_le_one₀ (zero_lt_iff.2 h_le_85)).2 hle
      rw [ValuationSubring.mem_comap] at height_ratio_le
      have h_loc_3757 : Ψ q ≠ 0 := (map_ne_zero Ψ).2 tan_101
      have heq : Ψ η * J ^ m = Ψ (η / q ^ m) * (Ψ q * J) ^ m := by
        rw [map_div₀, map_pow, mul_pow]
        field_simp
      rw [heq]
      exact mul_mem height_ratio_le (pow_mem h_mem_2459 m)
  have hW := (h_loc_21923 _ h_loc_24806).1 h_loc_11310 0
  rw [(com_102 m η mat_106.1).2] at hW
  exact hW

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
