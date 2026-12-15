import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import P.Place_M05755
import P.ComputableNatMul_M19748
import P.EqOfFrequentlyEqOfContinuousAt_M64736

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AnalyticDifferentials_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X} {σ : RingAut ℂ}

open Metric Polynomial in
theorem exists_local_quotient {W : Set (Fin g → ℂ)} (hW : IsOpen W) {x} (hx : x ∈ W)
    {p b : (Fin g → ℂ) → ℂ}
    (hp : DifferentiableOn ℂ p W) (hb : DifferentiableOn ℂ b W) (h₀ : ∃ᶠ z in 𝓝 x, b z ≠ 0) :
    ∃ (W₁ : Set _) (q p' : (Fin g → ℂ) → ℂ), IsOpen W₁ ∧ x ∈ W₁ ∧ W₁ ⊆ W ∧ DifferentiableOn ℂ q W₁ ∧
      DifferentiableOn ℂ p' W₁ ∧ (∀ z ∈ W₁, p z * q z = p' z * b z) ∧ ∀ W₂ ⊆ W₁, IsOpen W₂ →
        ∀ a a' : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ a W₂ → DifferentiableOn ℂ a' W₂ →
          (∀ z ∈ W₂, p z * a z = a' z * b z) →
            ∃ c, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z * q z := by
  obtain ⟨v, wed_100⟩ := exists_line_frequently_ne_zero hW hx hb h₀
  have extension_set_of_finset : Continuous fun q : (Fin g → ℂ) × ℂ => q.1 + q.2 • v := by fun_prop
  have logarithmic_error_bound := hW.preimage extension_set_of_finset
  have dp : DifferentiableOn ℂ (fun q : (Fin g → ℂ) × ℂ => p (q.1 + q.2 • v)) _ :=
    hp.comp (by fun_prop) (Set.mapsTo_preimage _ W)
  have pulled_back_operator_condition : DifferentiableOn ℂ (fun q : (Fin g → ℂ) × ℂ => b (q.1 + q.2 • v)) _ :=
    hb.comp (by fun_prop) (Set.mapsTo_preimage _ W)
  obtain ⟨r, η, tendsto_inv_pow_at_top_zero, -, eta_pos, hη⟩ := exists_small_uniform_disc logarithmic_error_bound pulled_back_operator_condition (w := x) (by simpa) wed_100 one_pos
  have sigma_mem_subring : ball x η ⊆ W := fun z hz => by simpa using (hη z hz).1 0 (mem_closedBall_self tendsto_inv_pow_at_top_zero.le)
  have ana_103 : ∀ {f : (Fin g → ℂ) → ℂ}, DifferentiableOn ℂ f W → ∀ z ∈ ball x η,
      AnalyticOnNhd ℂ (fun ζ : ℂ => f (z + ζ • v)) (closedBall 0 r) := fun hf z hz ζ k =>
    (analytic_on_nhd_of_differentiable_on_2 hW hf _ ((hη z hz).1 ζ k)).fun_comp_of_eq (by
      fun_prop) rfl
  let φ := fun z => (fun ζ : ℂ => p (z + ζ • v)) / fun ζ : ℂ => b (z + ζ • v)
  have core := fun z hz => exists_derivation_relation tendsto_inv_pow_at_top_zero (ana_103 hp z hz) (ana_103 hb z hz)
    (hη z hz).2
  have inst_normalized_inverse_data_linear : ∀ S, DifferentiableOn ℂ (fun z => analytic_polynomial_functional (φ z) r S) (ball x η) :=
    fun S z hz => by
    simp only [analytic_polynomial_functional, lsum_apply, Polynomial.sum, LinearMap.smulRight_apply]
    refine (DifferentiableAt.fun_sum fun k _ =>
      DifferentiableAt.fun_const_smul (differentiable_circle_integral
      (pulled_back_operator_condition.continuousOn.isOpen_inter_preimage logarithmic_error_bound isOpen_compl_singleton)
      (F := fun q => q.2 ^ k * (p (q.1 + q.2 • v) * (b (q.1 + q.2 • v))⁻¹))
      (DifferentiableOn.mul (by fun_prop) ((dp.mono fun _ k => k.1).mul
        ((pulled_back_operator_condition.mono fun _ k => k.1).inv fun _ k => k.2))) tendsto_inv_pow_at_top_zero.le fun ζ k =>
      ⟨(hη z hz).1 ζ (sphere_subset_closedBall k), (hη z hz).2 ζ k⟩) _).differentiableWithinAt
  have exists_continuous_polynomial_divided_difference : ∀ {d : ℕ} (A : (Fin g → ℂ) → Matrix (Fin d) (Fin d) ℂ),
      (∀ i j, DifferentiableOn ℂ (A · i j) (ball x η)) →
        DifferentiableOn ℂ (fun z => (A z).det) (ball x η) := fun A hA => by
    simp only [det_apply']
    refine .fun_sum fun σ _ => .const_mul ?_ _
    induction (Finset.univ : Finset (Fin _)) using Finset.induction_on with
    | empty => simp
    | insert i s k ih => simpa only [Finset.prod_insert k] using (hA _ _).fun_mul ih
  have ex : ∃ d : ℕ, ∀ z ∈ ball x η, ∃ S : ℂ[X], S ≠ 0 ∧ S.degree < d ∧ derivation_relation (φ z) r S := by
    by_contra! k
    choose y mixed_anticommutator_eq_scaled_delta y2 using k
    choose T hT using fun d => exists_polynomial_moment_det_ne_zero fun S a b => by_contra fun c => y2 d S c a b
    have := (isOpen_ball (x := x) (ε := η)).baireSpace
    obtain ⟨z, hz⟩ := @Dense.nonempty _ _ _ ⟨⟨x, mem_ball_self eta_pos⟩⟩ (dense_iInter_of_isOpen_nat
      (f := fun d => {z : ball x η | (of fun a (i : Fin d) =>
        analytic_polynomial_functional (φ z) r (X ^ i.1 * T d a)).det ≠ 0})
      (fun d => isOpen_ne_fun (exists_continuous_polynomial_divided_difference _ fun _ _ => inst_normalized_inverse_data_linear _).continuousOn.domRestrict continuous_const)
      fun d z => mem_closure_iff_frequently.2 (by
        have := frequently_ne_zero_on_ball (exists_continuous_polynomial_divided_difference _ fun _ _ =>
          inst_normalized_inverse_data_linear _) (mixed_anticommutator_eq_scaled_delta d) (hT d) z z.2
        rwa [← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq, frequently_map] at this))
    obtain ⟨Q, q0, bracket_quadratic_form_le⟩ := (core z z.2).1
    exact q0 (eq_zero_of_degree_lt_of_det_ne_zero (Set.mem_iInter.1 hz (Q.natDegree + 1)) Q
      (degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_self _)) bracket_quadratic_form_le)
  obtain ⟨d, hd, y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ d : ℕ,
      (∀ z ∈ ball x η, ∃ S : ℂ[X], S ≠ 0 ∧ S.degree < (d + 1 : ℕ) ∧ derivation_relation (φ z) r S) ∧
      ∃ z ∈ ball x η, ∀ S : ℂ[X], S ≠ 0 → S.degree < d → ¬ derivation_relation (φ z) r S := by
    classical
    obtain ⟨d, e⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun e => by
      obtain ⟨S, a, b, -⟩ := Nat.find_spec ex x (mem_ball_self eta_pos)
      exact a (polynomial_eq_sum_coeff (e ▸ b))
    exact ⟨d, (show Nat.find ex = d + 1 from e) ▸ Nat.find_spec ex, by
      simpa using Nat.find_min ex (e ▸ d.lt_succ_self)⟩
  obtain ⟨T, hT⟩ := exists_polynomial_moment_det_ne_zero fun S a b => by_contra fun c => y2 S c a b
  let A := fun z => of fun a (i : Fin d) => analytic_polynomial_functional (φ z) r (X ^ i.1 * T a)
  have mal_100 := exists_continuous_polynomial_divided_difference A fun _ _ => inst_normalized_inverse_data_linear _
  have h_loc_13883 := frequently_ne_zero_on_ball mal_100 mixed_anticommutator_eq_scaled_delta hT
  have local_congruence_of_intertwining : ∀ c : Fin d → ℂ, (X ^ d + ∑ i, C (c i) * X ^ i.1).Monic ∧
      (X ^ d + ∑ i, C (c i) * X ^ i.1).degree = d :=
        fun c => ⟨monic_X_pow_add (degree_sum_fin_lt c),
    by rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c),
      degree_X_pow]⟩
  have key := fun z hz (h : (A z).det ≠ 0) c hc => ((core z hz).2 _ (by
    obtain ⟨S, a, b, e⟩ := hd z hz
    exact derivation_relation_matrix h a b e (c := c) hc)).imp_right fun k => k (local_congruence_of_intertwining c).1 fun S a =>
      eq_zero_of_degree_lt_of_det_ne_zero h S ((local_congruence_of_intertwining c).2 ▸ a)
  choose c c1 c2 using fun i => exists_differentiable_factor_2 isOpen_ball
    (C := max r 1 ^ d * d.choose (d / 2))
    (f := fun z => (A z).cramer (fun a => -analytic_polynomial_functional (φ z) r (X ^ d * T a)) i)
    (exists_continuous_polynomial_divided_difference _ fun a j => by
      simp only [updateCol_apply]
      split_ifs
      exacts [(inst_normalized_inverse_data_linear _).neg, inst_normalized_inverse_data_linear _]) mal_100 h_loc_13883 fun z hz h => by
      have e := fun i =>
        (div_mul_cancel₀ ((A z).cramer (fun a => -analytic_polynomial_functional (φ z) r (X ^ d * T a)) i) h).symm
      have := coeff_bdd_of_roots_le (RingHom.id ℂ) (local_congruence_of_intertwining _).1 (IsAlgClosed.splits _)
        (natDegree_eq_of_degree_eq_some (local_congruence_of_intertwining _).2).le
        (fun ζ k => ((key z hz h _ e).2.1 ζ (by simpa using (mem_roots'.1 k).2)).1) i
      rw [e i, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [coeff_X_pow, Fin.val_inj, i.2.ne] using this
  replace key := fun z hz h => key z hz h (c · z) fun i => c2 i z hz
  let G := fun q : (Fin g → ℂ) × ℂ => (X ^ d + ∑ i, C (c i q.1) * X ^ i.1).eval q.2
  have bounded_relation_complexity_comp : DifferentiableOn ℂ G (Prod.fst ⁻¹' ball x η) := by
    simp only [G, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    exact .add (by fun_prop) (.fun_sum fun i _ =>
      ((c1 i).comp (f := Prod.fst) differentiableOn_fst fun _ k => k).mul (by fun_prop))
  have h_mem_741 := (isOpen_ball (x := x) (ε := η)).preimage (continuous_fst (Y := ℂ))
  have dq : DifferentiableOn ℂ (fun z => G (z, 0)) (ball x η) := bounded_relation_complexity_comp.comp (by fun_prop) fun _ k => k
  have h_diff_66 : DifferentiableOn ℂ (fun z => (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, r),
      (ζ - 0)⁻¹ * (G (z, ζ) * p (z + ζ • v) / b (z + ζ • v))) (ball x η) := fun z hz =>
    ((differentiable_quotient_integral (h_mem_741.inter logarithmic_error_bound) ((bounded_relation_complexity_comp.mono Set.inter_subset_left).mul
      (dp.mono Set.inter_subset_right))
      (pulled_back_operator_condition.mono Set.inter_subset_right) tendsto_inv_pow_at_top_zero fun ζ k => ⟨⟨hz, (hη z hz).1 ζ
        (sphere_subset_closedBall k)⟩, (hη z hz).2 ζ k⟩).const_mul _).differentiableWithinAt
  refine ⟨_, _, _, isOpen_ball, mem_ball_self eta_pos, sigma_mem_subring, dq, h_diff_66, fun z hz => ?_,
    fun V sV le_valuation_subring_of_mem a a' ha ha' e => exists_differentiable_quotient_1 le_valuation_subring_of_mem (fun w hw =>
      ?_) fun w hw => ?_⟩
  · have o := isOpen_ball.mem_nhds hz
    exact eq_of_frequently_eq_of_continuous_at_1 (((hp.mono sigma_mem_subring).mul dq).continuousOn.continuousAt o)
      ((h_diff_66.mul (hb.mono sigma_mem_subring)).continuousOn.continuousAt o)
      (((h_loc_13883 z hz).and_eventually o).mono fun y k => by
        simpa only [zero_smul, add_zero, Pi.mul_apply, G] using (key y k.2 k.1).1)
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (h₀.and_eventually (ball_mem_nhds x eta_pos)).exists
    refine frequently_frequently_nhds.1 (((h_loc_13883 w (sV hw)).and_eventually
      (isOpen_ball.mem_nhds (sV hw))).mono fun z k => ?_)
    have o := isOpen_ball.mem_nhds k.2
    exact ((frequently_ne_zero_on_ball (hb.mono sigma_mem_subring) y2 mixed_anticommutator_eq_scaled_delta z k.2).and_eventually
      (((mal_100.continuousOn.continuousAt o).eventually_ne k.1).and o)).mono fun u t t' =>
        t.1 (by simpa using ((key u t.2.2 t.2.1).2.1 0 t').2)
  · simpa using local_analytic_quotient_criterion ((h_mem_741.inter (le_valuation_subring_of_mem.preimage extension_set_of_finset)).inter
      (isOpen_lt continuous_snd.norm
        (continuous_const (y := r)))) (F := fun q => a (q.1 + q.2 • v))
      (ha.comp (by fun_prop) fun _ k => k.1.2) (bounded_relation_complexity_comp.mono fun _ k => k.1.1) (w := w)
      ⟨⟨sV hw, by simpa⟩, by simpa⟩
      ((Filter.Eventually.frequently (mem_of_superset (nhdsNE_le_cofinite 0
        (finite_setOfPred_isRoot (local_congruence_of_intertwining (c · w)).1.ne_zero).compl_mem_cofinite) fun _ k =>
          k)).filter_mono
          nhdsWithin_le_nhds)
      fun s s0 => mem_of_superset (le_valuation_subring_of_mem.mem_nhds hw) fun y hy => (h_loc_13883 y (sV hy)).mono fun z hz k =>
        (key z (k 0 (mem_ball_self s0)).1.1 hz).2.2 s
          (le_of_forall_lt_imp_le_of_dense fun t residue_approximation_of_discrete_norm => by
          rcases le_total t 0 with c | c
          · exact c.trans tendsto_inv_pow_at_top_zero.le
          · simpa [abs_of_nonneg c] using
              le_of_lt (show ‖(t : ℂ)‖ < r from (k t (by simpa [abs_of_nonneg c])).2))
          _ (fun ζ => a' (z + ζ • v)) (ha.comp (by fun_prop) fun ζ m => (k ζ m).1.2)
          (ha'.comp (by fun_prop) fun ζ m => (k ζ m).1.2) fun ζ m => e _ (k ζ m).1.2

end ExplicitBounds_1.AnalyticDifferentials_1
