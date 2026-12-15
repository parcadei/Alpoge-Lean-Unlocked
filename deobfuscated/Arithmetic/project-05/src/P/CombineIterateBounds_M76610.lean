import P.BasicCondition_M46707
import P.EffectiveFormBoundMono_M90605
import P.CyclotomicCoordinateCriterion_M56503
import P.Jump_M35996

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries_1.LogCotangent_1
  w_arith.V.EffectiveForm_1

namespace basic_condition_1

theorem auxiliary_index_card_le {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  blo_104.lift.le (i := 2) le_rfl (by norm_num)

theorem combine_iterate_bounds {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {g d e : ℕ} {h Z L : ℝ} (hh : 0 ≤ h) (hL : 1 ≤ L)
    (hz : ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h ≤ Z + (faltings_coset_bound G (G g) d : ℝ) * L) :
    ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ Z + (G' (g + d) : ℝ) * L := by
  have hG := blo_104.1
  have h_le_7478 : (g : ℝ) ≤ (G g : ℕ) := by exact_mod_cast (hG.weight_lt_of_boundary_bound g).le
  have hε : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 / (g + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : faltings_coset_bound G (G g) d ≤ G' (g + d) := by
    have h1 : G g ≤ G^[1] (g + d) := hG.1 (by omega)
    have h2 : d ≤ G^[1] (g + d) := (hG.le_iterate_of_growth 1 (g + d)).trans' (by omega)
    have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.apply_le_iterate_succ (hG.lev_100 h1 h2)
    exact blo_104.lift.le h3 (by norm_num)
  have hc' : (faltings_coset_bound G (G g) d : ℝ) ≤ G' (g + d) := by exact_mod_cast hc
  calc ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh
    _ ≤ Z + (faltings_coset_bound G (G g) d : ℝ) * L := hz
    _ ≤ Z + (G' (g + d) : ℝ) * L := by gcongr

theorem one_le_one_add_log_abs_discr (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end basic_condition_1

open arithmetic_geometry_condition_11 intermediate_number_field_bound_1 basic_condition_1 ArithmeticGeometry_3 in
theorem basic_number_field_condition : basic_condition_1 := by
  intro uniform_basis_bound presentation geometric_polynomial_criterion symmetric_index_compatibility filtration_transport_of_isometry G G' blo_104 resize height_bound_of_log_estimate g K _ θ A r c hc s e hs hsS eva_108 h_loc_10644
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, hlo_122, _, _, hf⟩ :=
    exists_homogeneous_chart_system uniform_basis_bound presentation geometric_polynomial_criterion resize hc
  have hirr := coordinate_criterion_of_compatibility geometric_polynomial_criterion hρ hΛ hf
  obtain ⟨CyclotomicBaseField, _, _, o, ξ, h_loc_23709, h_arg_1709, hadj, hξ⟩ := exists_generic_evaluation (E := Algebraic_1) hρ hirr
  have h_mem_584 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic_1, polynomial_system_at_point ρ y → aeval y q = 0) :=
    fun q m hq => homogeneous_point_criterion hρ hirr h_loc_23709 hξ hq
  have hgen := cyclotomic_coordinate_criterion (ω := ω) hρ hΛ h_loc_23709 h_arg_1709 hadj h_mem_584
  have co_mul_vec_eq_map_of_real_mul_vec := exists_point_iff_polynomial_system hρ hΛ hf
  have h_ne_zero_865 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := eva_108
    exact fun h => hsy ((h_mem_584 s e hs).1 h y ((co_mul_vec_eq_map_of_real_mul_vec y).1 ⟨P, hy⟩))
  have h_loc_6057 : ω.Med_100 ξ s := fun b _ hb => normalized_eval_zero_iff hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := h_loc_10644 g m hg (fun P y hy hsy => hgs y ((co_mul_vec_eq_map_of_real_mul_vec y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy h_loc_23498 => by obtain ⟨P, hP⟩ := (co_mul_vec_eq_map_of_real_mul_vec y).2 hy; exact ht P y hP h_loc_23498⟩
  have h_loc_3212 := symmetric_index_compatibility K r (Fin n) ρ hρ ω G₁ span closed CyclotomicBaseField o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), h_ne_zero_865⟩
  have h_loc_13063 := filtration_transport_of_isometry K r (Fin n) ρ hρ ω G₁ span closed CyclotomicBaseField o ξ hgen hΛ
  obtain ⟨q, m, h_mem_1460, hq, h_loc_10213, h⟩ := height_bound_of_log_estimate (G g) K θ r (Fin n) ρ hρ ω G₁ span closed hlo_122 CyclotomicBaseField o ξ hgen h_loc_13063 s e hs
    (sized_mono (blo_104.1.weight_lt_of_boundary_bound g).le hsS) h_loc_6057 h_loc_3212
  refine ⟨q, m, sized_mono (auxiliary_index_card_le blo_104 g) h_mem_1460, hq, ?_, fun F _ h_loc_8778 P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact h_loc_10213 ((h_mem_584 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (co_mul_vec_eq_map_of_real_mul_vec y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion h_loc_8778).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic_1 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨torus_approximation_of_linear_maps f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_boundary_preimage_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_boundary_preimage_iff f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (homogeneous_aeval_eq_zero_iff ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [coordinate_height_eq_zero hΛ, mul_zero, add_zero] at hz'
    exact .inr (combine_iterate_bounds blo_104 (logHeight_nonneg z) (one_le_one_add_log_abs_discr F) hz')

end AbelianSetting_1
