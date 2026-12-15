import Mathlib
import P.ExistsUniformIntegralSpanBound_M83926
import P.MatrixReductionOfHeightBounds_M90645
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index finite_scale_index.L Matrix

theorem finite_index_span_mono_2 {n : ℕ} {U : RootCorootAxioms n} {X X' : ℕ} (h : fib_100.finite_index_span_condition U X) (l : X ≤ X') : fib_100.finite_index_span_condition U X' :=
  h.trans (Submodule.span_mono (by
    rintro _ ⟨m, a, rfl, b⟩
    exact ⟨m, a, rfl, fun i => (b i).trans (by exact_mod_cast l)⟩))

theorem power_le_growth_bound {R c : ℕ} (B : ContainsSpecialLinear_1 R) (hc : c ≤ A 3 R) : (A 1 R + 2) ^ c ≤ A 9 R := by
  have p : A 1 R + 2 ≤ A 3 R := by
    have h1 : A 1 R + 2 ≤ A 2 R := by
      rw [NumberFieldPolynomials_5.iterate_bound_succ (j := 1)]
      have := add_lt_ack 6 (A 1 R)
      omega
    exact h1.trans (NumberFieldPolynomials_5.level_bound_mono (by norm_num))
  exact (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B p hc).trans (NumberFieldPolynomials_5.level_bound_mono (by norm_num))

theorem exists_integer_of_mul_prod_den {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    ∃ m : ℤ, ((∏ j, (r j).den : ℕ) : ℚ) * r i = m := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  refine ⟨k * (r i).num, ?_⟩
  rw [hk]
  push_cast
  rw [show ((r i).den : ℚ) * k * r i = k * (r i * (r i).den) by ring, Rat.mul_den_eq_num]

theorem finite_index_theorem_2 : finite_index_condition := by
  intro D R z hB hn hz hab
  have h_loc_21572 : dependent_automorphy_entries ℂ R (block_mem_lie_algebra_iff z) := fun j => by
    have h0 : is_dependent_over_set R (z j.1) := hz (j.1, ())
    exact PolynomialMethods.K.ValuedSubfields_1.dependent_map Complex.ofRealHom h0
  obtain ⟨hL, -⟩ := PolynomialMethods.K.box_parametrization_principle.number_field_valuation_property_holds (Fin D.n) R {block_mem_lie_algebra_iff z} hB (by simpa using hn) (by
    rintro l rfl
    exact h_loc_21572)
  let PolynomialExpressionBound : Set (complex_coordinate_condition D.n ℤ) := {a | (∀ i, |a i| ≤ (A 1 R : ℤ)) ∧ ∑ i, (a i : ℝ) * z i = 0}
  obtain ⟨T, hT⟩ : ∃ T : RootCorootAxioms D.n, ∀ w, w ∈ T ↔ ∀ a ∈ PolynomialExpressionBound, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ⬝ᵥ w = 0 :=
    ⟨⨅ a ∈ PolynomialExpressionBound, fib_100.bounded_integral_flat_relation.dot_singleton_coordinate (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a), fun w => by simp only [Submodule.mem_iInf]; rfl⟩
  have h_loc_11894 : fib_100.bounded_integral_flat_relation.CutOutInWeight_1 T (A 1 R) := ⟨PolynomialExpressionBound, fun s hs i => hs.1 i, fun x =>
    (hT x).trans (forall₂_congr fun a _ => by rw [dotProduct_comm])⟩
  obtain ⟨c, hc, hk⟩ := fib_100.bounded_integral_flat_relation.centralizer_mem_span hB hn
  have commuting_matrix_polynomial_relation := hk T (A 1 R) h_loc_11894
  have h_mem_457 : z ∈ derivation_residue_set (D.subobject_of_weighted_submodule z) := mem_residue_set_sinf.2 fun _ h => h.2
  have hTm : T ≤ D.subobject_of_weighted_submodule z := by
    intro x hx
    by_contra hxn
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxn inferInstance
    have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
    set r : complex_coordinate_condition D.n ℚ := fun i => f fun j => if i = j then 1 else 0 with hr
    have hr0 : ∀ u ∈ D.subobject_of_weighted_submodule z, u ⬝ᵥ r = 0 := fun u hu =>
      (e u).trans ((Submodule.mem_bot ℚ).1 (f2.le (Submodule.mem_map_of_mem hu)))
    have hW : derivation_residue_set (D.subobject_of_weighted_submodule z) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (cartier_operator_of_perfect_field r)) := mul_vec_mem_of_generators.2 fun u hu => by
      show cartier_operator_of_perfect_field r ⬝ᵥ cartier_operator_of_perfect_field u = 0
      have h1 : cartier_operator_of_perfect_field r ⬝ᵥ cartier_operator_of_perfect_field u = ((u ⬝ᵥ r : ℚ) : ℝ) := by
        simp only [cartier_operator_of_perfect_field, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, hr0 u hu, Rat.cast_zero]
    have h_ne_zero_640 : cartier_operator_of_perfect_field r ⬝ᵥ z = 0 := hW h_mem_457
    set d : ℕ := ∏ j, (r j).den with hd
    have d0 : (d : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (r j).den_nz)
    choose m hm using exists_integer_of_mul_prod_den r
    have hxU : ((d : ℚ) • r) ∈ {x : Fin D.n → ℚ | ∀ l ∈ ({block_mem_lie_algebra_iff z} : Set (Fin D.n → ℂ)), l ⬝ᵥ (fun i => (x i : ℂ)) = 0} := by
      rintro l rfl
      have h2 : ((cartier_operator_of_perfect_field r ⬝ᵥ z : ℝ) : ℂ) = 0 := by rw [h_ne_zero_640, Complex.ofReal_zero]
      have h3 : block_mem_lie_algebra_iff z ⬝ᵥ (fun i => (((d : ℚ) • r) i : ℂ)) = (d : ℂ) * ((cartier_operator_of_perfect_field r ⬝ᵥ z : ℝ) : ℂ) := by
        simp only [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [h3, h2, mul_zero]
    have hden : ∀ i, (((d : ℚ) • r) i).den = 1 := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hm i]
      simp
    have nonvanishing_on_closed_ball_of_frequently := hL _ hxU hden
    have abv_100 : ((d : ℚ) • r) ⬝ᵥ x = 0 := by
      refine AddSubgroup.closure_induction (p := fun y _ => y ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ nonvanishing_on_closed_ball_of_frequently
      · intro s hs
        obtain ⟨hsU, det_eq_weight_two_minor⟩ := hs
        have hsa : s = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => (s i).num) := funext fun i => by
          simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
          exact ((Rat.den_eq_one_iff _).1 (det_eq_weight_two_minor i).1).symm
        have h5 : ∑ i, (z i : ℂ) * ((s i : ℚ) : ℂ) = 0 := by simpa [block_mem_lie_algebra_iff, dotProduct] using hsU (block_mem_lie_algebra_iff z) rfl
        have ha : (fun i => (s i).num) ∈ PolynomialExpressionBound := by
          refine ⟨fun i => ?_, ?_⟩
          · have h4 := (det_eq_weight_two_minor i).2
            rw [← (Rat.den_eq_one_iff _).1 (det_eq_weight_two_minor i).1] at h4
            exact_mod_cast h4
          · apply Complex.ofReal_injective
            push_cast
            rw [← h5]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hq : ((s i : ℚ) : ℂ) = ((s i).num : ℂ) := by
              rw [← Rat.cast_intCast (α := ℂ)]
              exact congrArg _ ((Rat.den_eq_one_iff _).1 (det_eq_weight_two_minor i).1).symm
            rw [hq]
            ring
        show s ⬝ᵥ x = 0
        rw [hsa]
        exact (hT x).1 hx _ ha
      · exact zero_dotProduct _
      · intro a b _ _ ha hb
        show (a + b) ⬝ᵥ x = 0
        rw [add_dotProduct, ha, hb, add_zero]
      · intro a _ ha
        show (-a) ⬝ᵥ x = 0
        rw [neg_dotProduct, ha, neg_zero]
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, e x] at abv_100
    exact f1 ((mul_eq_zero.1 abv_100).resolve_left d0)
  have hsub : D.Sub T := fun x hx x' hx' => by
    have h7 : ad D.L ℚ x *ᵥ x' ∈ D.aev_100 (D.subobject_of_weighted_submodule z) := Submodule.subset_span ⟨x, hTm hx, x', hTm hx', rfl⟩
    rw [hab, Submodule.mem_bot] at h7
    rw [h7]
    exact T.zero_mem
  have h_loc_16434 : z ∈ derivation_residue_set T := mem_real_span_of_rational_duals.2 fun φ => (hT _).2 fun a ha => by
    have h1 : ∑ i, ((a i : ℚ)) • z i = 0 := by
      rw [← ha.2]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, Rat.cast_intCast]
    calc prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ⬝ᵥ (φ ∘ z) = φ (∑ i, ((a i : ℚ)) • z i) := by
          simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, dotProduct, Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [h1, map_zero]
  have e : D.subobject_of_weighted_submodule z = T := le_antisymm (sInf_le ⟨hsub, h_loc_16434⟩) hTm
  rw [e]
  exact finite_index_span_mono_2 commuting_matrix_polynomial_relation (power_le_growth_bound hB hc)

end PolynomialMethods.PolynomialGrowth
