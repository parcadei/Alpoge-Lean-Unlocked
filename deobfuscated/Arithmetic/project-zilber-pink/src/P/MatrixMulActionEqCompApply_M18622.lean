import P.DifferentialBoundOfHeightBound_M72585
import P.AlgebraicRelationOfCofiniteSpecializat_M49662

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.Int_100
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates)

theorem matrix_mul_action_eq_comp_apply (hL : nondegenerate_matrix_conditions) {g : ℕ} (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  have e : exists_derivation_over_algebraic_extension (γ * δ).1 = exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, e]
  exact ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1

theorem congruent_mul_inv_of_map_eq {g N : ℕ} {γ δ : GermExpressionBound g}
    (h : γ.1.map (Int.cast : ℤ → ZMod N) = δ.1.map (Int.cast : ℤ → ZMod N)) : congruent_at_prime N (γ * δ⁻¹).1 1 := by
  have e1 : δ.1 * δ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
  have e2 : (γ * δ⁻¹).1 - 1 = (γ.1 - δ.1) * δ⁻¹.1 := by rw [sub_mul, e1]; rfl
  intro i j
  rw [e2, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun h i) k).symm

theorem projection_mem_ball {n : ℕ} {w wei_121 : Fin (n + 1) → ℂ} {r : ℝ} (hr : 0 < r) (h : w ∈ ball wei_121 r) :
    bounded_weighted_family_estimate w ∈ ball (bounded_weighted_family_estimate wei_121) r :=
  (dist_pi_lt_iff hr).2 fun _ => (dist_pi_lt_iff hr).1 h _

theorem polynomial_extension_of_nondegenerate (polynomial_differential_condition_4 : zilber_pink_height_bound_1) (hP1 : F.scaled_corrections_mem_valuation_subring) (blo_104 : holds_for_admissible_forms.continuous_derivative_bound_3) (hA : valuative_descent_condition) (h_loc_10865 : complex_tuple_arithmetic_condition) (hL : nondegenerate_matrix_conditions) : stabilizer_index_and_conjugate_bounds := by
  intro g M m n h_loc_24748 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l G hT hξ hU local_orbit_comparison hl ok commuting_matrix_polynomial_relation s hs
  classical
  have hM : 0 < M := let ⟨_, ⟨_, ⟨h, _⟩, _⟩, _⟩ := h_loc_24748; h
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × IntegralLieBracketBasis g → L := Sum.elim ξ fun k => cond k.1 (G.U' k.2) (G.U k.2)
  let f : EquivariantFiltrationFamily (g + g) (Fin m) → Fin m ⊕ Bool × IntegralLieBracketBasis g → ℂ := fun q =>
    Sum.elim q.2 fun k => bounded_doubled_coordinates l c₀ (sym (invariant_form_block k.1 q.1)) k.2
  have hx : ∀ k, x k ∈ divisor_section_space_1 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a).1, (hU a).2]
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (invariant_form_block b p.2.1) ∈ exi_130 g ∧ number_field_evaluation_estimate M (sym (invariant_form_block b p.2.1)) c₀ ≠ 0 := by
    intro b p hp
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul, -⟩ := (local_orbit_comparison.homogeneous_system_of_integral_extension p hp).1
    cases b
    exacts [⟨a1, a3⟩, ⟨a2, le_one_sub_inv_mul⟩]
  have heq : ∀ (b : Bool) (γ : Γ), ∀ p ∈ 𝒮,
      sym (invariant_form_block b (exists_rational_matrix_polynomials γ.1 p.2).1) = arithmeticAction_1 (ρ b γ).1 (sym (invariant_form_block b p.2.1)) := by
    intro b γ p hp
    cases b
    exacts [(local_orbit_comparison.modular_action_equivariance γ p hp).1, (local_orbit_comparison.modular_action_equivariance γ p hp).2]
  let cls : Γ → Bool → upper_half_plane_relation g (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have h_mem_1036 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (exists_rational_matrix_polynomials γ.1 p.2) = f (exists_rational_matrix_polynomials δ.1 p.2) := by
    intro γ δ e p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, exists_rational_matrix_polynomials]
    · have hp' := hτ b _ (local_orbit_comparison.local_orbit_comparison.der_100 δ.1 δ.2 p hp)
      obtain ⟨-, _, h1⟩ := h_loc_10865 g M h_loc_24748 c₀ (ρ b (γ * δ⁻¹)) (local_orbit_comparison.st b _).1 (local_orbit_comparison.st b _).2
      have h2 := ((h1 _ hp'.1 hp'.2).2.2 l hl).2 (by rw [map_mul, map_inv]; exact congruent_mul_inv_of_map_eq (congrFun e b))
      have h3 : sym (invariant_form_block b (exists_rational_matrix_polynomials γ.1 p.2).1) = arithmeticAction_1 (ρ b (γ * δ⁻¹)).1 (sym (invariant_form_block b (exists_rational_matrix_polynomials δ.1 p.2).1)) := by
        rw [heq b γ p hp, heq b δ p hp, ← matrix_mul_action_eq_comp_apply hL _ _ (hτ b p hp).1, ← map_mul, inv_mul_cancel_right]
      show bounded_doubled_coordinates l c₀ (sym (invariant_form_block b (exists_rational_matrix_polynomials γ.1 p.2).1)) a = bounded_doubled_coordinates l c₀ (sym (invariant_form_block b (exists_rational_matrix_polynomials δ.1 p.2).1)) a
      rw [h3]
      exact congrFun h2 a
  have exi_115 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (complexify_polynomial_1 (rename_option_variables J))) =
      eval (bounded_weighted_family_estimate w) (complexify_polynomial_1 (rename_option_variables J)) := fun w => eval_rename _ _ _
  have h_loc_8932 : ∀ w : Option (Fin n) → ℂ, bounded_weighted_family_estimate (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (option_reindex_eq_iff.2 fun _ => rfl).symm
  let φ' : divisor_section_space_1 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (divisor_section_space_1 T).subtype
  have wed_100 : ∀ a ∈ divisor_section_space_1 T, val φ' a = G.j (s a) := fun a ha => val_of_cross_mul φ' ha
  obtain ⟨q, hq, e⟩ := differential_bound_of_height_bound polynomial_differential_condition_4 hP1 x hx G.j (rename (finSuccEquiv n).symm (complexify_polynomial_1 (rename_option_variables J)))
    {a | ∃ q, (bounded_weighted_family_estimate a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := local_orbit_comparison.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [h_loc_8932], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [exi_115]; exact (local_orbit_comparison.local_orbit_comparison.mem _ hq).1)
    (fun wei_121 h0 => by
      rw [exi_115] at h0
      obtain ⟨r, hr, 𝓑, exi_122, evr_100, blm_100⟩ := local_orbit_comparison.local_orbit_comparison.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (exists_rational_matrix_polynomials (Function.invFun cls c).1 (t (bounded_weighted_family_estimate w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ exi_122, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (evr_100 t ht).2 (bounded_weighted_family_estimate w) (projection_mem_ball hr hw)
        have hm' := fun w hw => local_orbit_comparison.local_orbit_comparison.der_100 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (bounded_weighted_family_estimate (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (bounded_weighted_family_estimate w)) w :=
          ((evr_100 t ht).1 _ (projection_mem_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => exists_rational_matrix_polynomials (Function.invFun cls c).1 (t (bounded_weighted_family_estimate w))) w :=
          (DifferentiableAt.comp (g := act_on_analytic_coordinates (Function.invFun cls c).1) (f := fun w => (t (bounded_weighted_family_estimate w)).1) w
            (((blo_104 _).2.2 _).1 _ (local_orbit_comparison.hs _ (hm w hw))).differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun q : EquivariantFiltrationFamily (g + g) (Fin m) => bounded_doubled_coordinates l c₀ (sym (invariant_form_block b q.1)) a) w
            (analytic_at_of_nonzero_denominator hA l c₀ b a _ (hτ b _ (hm' w hw)).1 (hτ b _ (hm' w hw)).2).differentiableAt d2
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := blm_100 _ hq (projection_mem_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = exists_rational_matrix_polynomials γ (t (bounded_weighted_family_estimate a.1)) from e']
        exact h_mem_1036 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (bounded_weighted_family_estimate a.1, t (bounded_weighted_family_estimate a.1)) ((evr_100 t ht).2 _ (projection_mem_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, mem_subfield_of_algebraic_sequence, -, u4⟩, hφ⟩ := commuting_matrix_polynomial_relation _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (option_reindex_eq_iff.1 (rfl : bounded_weighted_family_estimate a.1 = bounded_weighted_family_estimate a.1) i).trans (option_reindex_eq_iff.1 u1 i).symm
      · rintro (i | ⟨_ | _, b⟩)
        exacts [mem_subfield_of_algebraic_sequence i, (u4 b).1.symm, (u4 b).2.symm])
    φ' (fun b hb => by rw [wed_100 b (algebraic_mem_section_space hb), hs b hb])
    (by
      have e1 : (eval (bounded_weighted_family_estimate fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (eval_int_mv_polynomial T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [bounded_weighted_family_estimate, eval_int_mv_polynomial, wed_100 _ (coordinate_mem_generated T i), alg_equiv_fix_generator]
      rw [exi_115]
      have h_loc_16021 : J ≠ 0 := fun h_loc_16021 => local_orbit_comparison.nd (by rw [h_loc_16021]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_loc_16021 ?_
      refine eval_int_mv_polynomial_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * J)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ k))
    rw [ok.root]; exact algebraic_of_positive_order (by omega) k)
  refine ⟨_, hq, congrArg bounded_weighted_family_estimate (funext fun i => wed_100 _ (coordinate_mem_generated T i)), fun i => ?_, fun k => ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (congrFun e (.inl i)).symm.trans (wed_100 _ (hξ i))
  · show G.j (s (G.ζ k)) = _
    rw [hs _ (hz k), ok.root]
  · exact (wed_100 _ (hU a).1).symm.trans (congrFun e (.inr (false, a)))
  · exact (wed_100 _ (hU a).2).symm.trans (congrFun e (.inr (true, a)))

end SiegelGeometry.weighted_degree_sequence_condition.Int_100
