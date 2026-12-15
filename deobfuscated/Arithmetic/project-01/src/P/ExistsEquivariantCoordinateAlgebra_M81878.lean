import P.FieldRangeLeOfRatiosGenerate_M86899
import P.DefinableVectorCombination_M22110

set_option autoImplicit false
namespace UniformPoints_1.FieldSpecialization
open Filter SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2

theorem exists_equivariant_coordinate_algebra {K L : Type} [Field K] [Field L] (φ : K →+* L) {E b m p c : ℕ} (τ : Fin p → K) (u : Fin c → Fin p → K) (f : K) :
    CompatibleTorsionAction E b m (φ ∘ τ) (fun j => φ ∘ u j) (φ f) ↔ CompatibleTorsionAction E b m τ u f := by
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have eventually_eq_of_equal_invariants : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), exists_section_derivative_matrix (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ exists_section_derivative_matrix u v ≠ 0 := fun u v => by rw [eval_complexity_bound, z]
  have e : ∀ (u : Fin p → K) (v : Fin p → Fin p → K) k,
      exi_138 (exists_section_derivative_matrix (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f) (φ ∘ τ) (φ ∘ u) 1 k = φ (exi_138 (exists_section_derivative_matrix u v ^ m / f) τ u 1 k) := fun u v k => by
    rw [eval_complexity_bound, ← map_pow, ← map_div₀, ← definable_vector_combination, map_one]
  constructor
  · rintro ⟨a1, a2, a3, le_one_sub_inv_mul, h1, h2, h3, v', h4, h5⟩
    choose v wed_100 using fun j a i => exists_preimage_of_local_period_chart φ (u := u j i) ((h4 j).2 i) a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := funext fun j => funext fun a => funext (wed_100 j a)
    exact ⟨a1, a2, a3, le_one_sub_inv_mul, (homogeneous_relation_of_graded_vanishing φ).1 h1, z.1 h2, fun a => z.1 (h3 a), v, fun j => ⟨(eventually_eq_of_equal_invariants _ _).1 (h4 j).1, fun i => (coordinate_derivative_of_simple_root φ).1 ((h4 j).2 i)⟩,
      (local_orbit_comparison φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).1 h5⟩
  · rintro ⟨a1, a2, a3, le_one_sub_inv_mul, h1, h2, h3, v, h4, h5⟩
    exact ⟨a1, a2, a3, le_one_sub_inv_mul, (homogeneous_relation_of_graded_vanishing φ).2 h1, z.2 h2, fun a => z.2 (h3 a), fun j a i => φ (v j a i),
      fun j => ⟨(eventually_eq_of_equal_invariants _ _).2 (h4 j).1, fun i => (coordinate_derivative_of_simple_root φ).2 ((h4 j).2 i)⟩,
      (local_orbit_comparison φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).2 h5⟩

theorem intermediate_polynomial_of_extension (grw : UniformPoints_1.eventual_polynomial_data_of_algebraicity) : UniformPoints_1.branched_fibers_and_lang_failure := by
  intro E Ω _ _ L _ _ φ e
  refine ⟨?_, fun top n => ?_⟩
  · rintro b n ⟨m, p, c, τ', u', f', l, q, h⟩ g
    obtain ⟨f, rfl⟩ := exists_nonzero_specialization_denominator φ (y := pre e n) q
    choose τ hτ using fun i => exists_nonzero_specialization_denominator φ (y := pre e n) (h i).1
    choose u hu using fun j i => exists_nonzero_specialization_denominator φ (y := pre e n) ((h i).2 j)
    obtain rfl : φ ∘ τ = τ' := funext hτ
    obtain rfl : (fun j => φ ∘ u j) = u' := funext fun j => funext (hu j)
    exact g b m p c τ u f ((exists_equivariant_coordinate_algebra φ τ u f).1 l)
  · have ex : ∃ b m p c, ∃ (τ : Fin p → Ω) (u : Fin c → Fin p → Ω) (f : Ω), CompatibleTorsionAction (E b) b m τ u f :=
      by_contra fun x => n fun b m p c τ u f l => x ⟨b, m, p, c, τ, u, f, l⟩
    obtain ⟨b, m, p, c, τ, u, f, l⟩ := ex
    have q : ∀ t : Ω, ∀ᶠ n in atTop, bounded_family_relation n (pre (φ ∘ e) n) (φ t) := fun t =>
      (((grw Ω Unit (fun _ => 0) t).2 e).1 (top.ge IntermediateField.mem_top)).mono fun n h => (valuation_eval_degree_bound φ (y := pre e n)).2 h
    refine ⟨b, ?_⟩
    filter_upwards [q f, eventually_all.2 fun i => q (τ i), eventually_all.2 fun i => eventually_all.2 fun j => q (u j i)] with n bracket_quadratic_form_le definable_formula_exists_arrays eva_104
    exact ⟨m, p, c, φ ∘ τ, fun j => φ ∘ u j, φ f, (exists_equivariant_coordinate_algebra φ τ u f).2 l, bracket_quadratic_form_le, fun i => ⟨definable_formula_exists_arrays i, eva_104 i⟩⟩

end UniformPoints_1.FieldSpecialization
