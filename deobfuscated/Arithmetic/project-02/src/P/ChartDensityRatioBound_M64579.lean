import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField Module
open scoped NNReal Classical

namespace ValuationTower_3

open Finset

variable {L K X : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] [AddCommGroup X] [Module L X]
  [Module.Finite L X]

theorem mat_100 (hC : Bou_101) (P : Place_1 L K) (l : X →ₗ[L] K) (m : ℤ) (U : Submodule L X)
    (h : ∀ u ∈ U, P.finrank_le_sum_local_contributions m (l u)) (k : ℕ) :
    ∃ U' ≤ U, finrank L U ≤ finrank L U' + k ∧ ∀ u ∈ U', P.finrank_le_sum_local_contributions (m + k) (l u) := by
  induction k with
  | zero => exact ⟨U, le_rfl, le_rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨U', h1, h2, h3⟩ := ih
    have z0 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
    have smul_aeval_mem_of_integral : ∀ n : ℤ, P.finrank_le_sum_local_contributions n (P.exists_bounded_homogeneous_reduction ^ n) := fun n =>
      .inr (by rw [P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 z0, P.rec_101 hC.algebraic_extension_condition_3, mul_one])
    have reg : ∀ u : U', P.finrank_le_sum_local_contributions 0 (l u * P.exists_bounded_homogeneous_reduction ^ (-(m + k))) := fun u =>
      add_neg_cancel (m + k) ▸ P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (h3 u u.2) (smul_aeval_mem_of_integral _)
    let f : U' →ₗ[L] L := ⟨⟨fun u => P.val (l u * P.exists_bounded_homogeneous_reduction ^ (-(m + k))), fun u v => by
      rw [← P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (reg u) (reg v), ← add_mul, ← map_add]
      rfl⟩, fun c u => by
      simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul]
      rw [Algebra.smul_def, mul_assoc, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
        (P.constant_regular_at_place hC.field_algebra_condition c) (reg u), P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]⟩
    refine ⟨(LinearMap.ker f).map U'.subtype, (Submodule.map_subtype_le _ _).trans h1, ?_, ?_⟩
    · have h4 := f.finrank_range_add_finrank_ker
      have h5 := (LinearMap.range f).finrank_le
      rw [finrank_self] at h5
      rw [Submodule.finrank_map_subtype_eq]
      omega
    · rintro _ ⟨u, hu, rfl⟩
      have h4 := P.sub_residue_mem_next hC.field_extension_condition_31 (reg u)
      rw [show P.val _ = 0 from hu, map_zero, sub_zero] at h4
      have h5 := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h4 (smul_aeval_mem_of_integral (m + k))
      rw [mul_assoc, ← zpow_add₀ z0, neg_add_cancel, zpow_zero, mul_one] at h5
      exact P.place_order_antitone (by push_cast; omega) h5

theorem nonneg_of_nonneg_on_cuts (hC : Bou_101) {ι : Type} (P : ι → Place_1 L K) (l : ι → X →ₗ[L] K) (m : ℤ) (k : ι → ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ u, (P i).finrank_le_sum_local_contributions m (l i u)) :
    ∃ U : Submodule L X, finrank L X ≤ finrank L U + ∑ i ∈ s, k i ∧ ∀ i ∈ s, ∀ u ∈ U, (P i).finrank_le_sum_local_contributions (m + k i) (l i u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨U', h3, h4, h5⟩ := mat_100 hC (P i) (l i) m U (fun u _ => h i (mem_insert_self _ _) u) (k i)
    refine ⟨U', by rw [sum_insert hi]; omega, fun j hj u hu => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact h5 u hu
    · exact h2 j hj u (h3 hu)

theorem chart_density_ratio_bound {Ω V : Type} [Field Ω] (b : Valuation Ω ℝ≥0)
    [AddCommGroup V] [Module Ω V] (h : ValuedSubspaceAxioms Ω V V b) {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    {g : Matrix (Fin r) (Fin r) Ω} (hg : g.det ≠ 0) (on : valued_family_condition b ν fun i => ∑ j, g i j • e j) :
    eta_100 (compact_chart_density_gluing Ω ν e) = -eta_100 (b g.det) ∧
      Submodule.span Ω (Set.range fun i => ∑ j, g i j • e j) = .span Ω (Set.range e) := by
  have e1 : ∀ i, ∑ j, g⁻¹ i j • ∑ k, g j k • e k = e i := fun i => by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (Ne.isUnit hg), Matrix.one_apply]
  have := h.log_derivative_eq_derivative_mul_inv_prod ν r _ g⁻¹ on
  simp only [e1] at this
  refine ⟨by rw [this, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, val_102],
    le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  · exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact e1 i ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem det_ne_zero_and_exists_bounded_forms {N : Type} [Field N] (b : Valuation N ℝ≥0) {r : ℕ} (h : ValuedSubspaceAxioms N (Fin r → N) (Fin r → N) b)
    (μ : (Fin r → N) → ℝ≥0) (g : Matrix (Fin r) (Fin r) N) (hg : valued_family_condition b μ g) :
    g.det ≠ 0 ∧ ∃ (l : Fin r → (Fin r → N) →ₗ[N] N) (c : Fin r → N), (∀ i, c i ≠ 0) ∧
      eta_100 (b g.det) = ∑ i, eta_100 (b (c i)) ∧ (∀ a s, (∀ i, b (a i) ≤ s) → ∀ i, b (l i a) ≤ s) ∧
      ∀ a s, (∀ i, b (l i a / c i) ≤ s) → μ a ≤ s := by
  have row : ∀ g : Matrix (Fin r) (Fin r) N, (fun i => ∑ j, g i j • (Pi.single j 1 : Fin r → N)) = g := fun g => by
    ext i j
    simp [Finset.sum_apply, Pi.single_apply]
  have dt : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, valued_family_condition b μ g → g.det ≠ 0 := fun h =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h.integral_extension_map)).ne_zero
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, valued_family_condition b μ g →
      eta_100 (compact_chart_density_gluing N μ fun j => Pi.single j 1) = -eta_100 (b g.det) := fun k =>
    (chart_density_ratio_bound b h (dt k) (by rwa [row])).1
  have sp : ∀ {μ} {g : Matrix (Fin r) (Fin r) N}, valued_family_condition b μ g → PeriodPairCorrespondence b μ ⊤ := fun k =>
    ⟨r, _, Submodule.eq_top_of_finrank_eq (by rw [PeriodPairCorrespondence.linear_independent_smul_generator k rfl]; simp), k⟩
  have exists_uniformization_lattice : valued_family_condition b (fun a => univ.sup fun i => b (a i)) (1 : Matrix (Fin r) (Fin r) N) := fun a => by
    simp [Finset.sum_apply, Matrix.one_apply]
  obtain ⟨r', f, c, f1, f2, map_ring_bifiltration_exp_mul_exp, -⟩ := h.common _ μ ⊤ (sp exists_uniformization_lattice) (sp hg)
  obtain rfl : r = r' := by simpa using PeriodPairCorrespondence.linear_independent_smul_generator f2 f1
  have c0 : ∀ i, c i ≠ 0 := fun i e => map_ring_bifiltration_exp_mul_exp.integral_extension_map.ne_zero i (by rw [e, zero_smul])
  let B := Basis.mk f2.integral_extension_map f1.ge
  have hB : ∀ a, ∑ i, B.coord i a • f i = a := fun a => by simpa [B] using B.sum_repr a
  refine ⟨dt hg, B.coord, c, c0, ?_, fun a s ha i => ?_, fun a s ha => ?_⟩
  · have h1 := (eigenvalue_valuation_eq_of_integral_left_mul hg).symm.trans (eigenvalue_valuation_eq_of_integral_left_mul (g := .of fun i j => c i * Matrix.of f i j) map_ring_bifiltration_exp_mul_exp)
    have h2 := (eigenvalue_valuation_eq_of_integral_left_mul exists_uniformization_lattice).symm.trans (eigenvalue_valuation_eq_of_integral_left_mul (g := .of f) f2)
    rw [Matrix.det_mul_column, map_mul, map_prod, val_131 (prod_ne_zero_iff.2 fun i _ => b.ne_zero_iff.2 (c0 i))
      (b.ne_zero_iff.2 (dt (g := .of f) f2)), log_prod_1 _ _ fun i _ => b.ne_zero_iff.2 (c0 i)] at h1
    rw [Matrix.det_one, map_one, multiplier_one] at h2
    linarith
  · have := f2 fun i => B.coord i a
    rw [hB] at this
    exact ((le_sup (f := fun i => b (B.coord i a)) (mem_univ i)).trans_eq this.symm).trans
      (Finset.sup_le fun i _ => ha i)
  · have := map_ring_bifiltration_exp_mul_exp fun i => B.coord i a / c i
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _), hB] at this
    exact this.trans_le (Finset.sup_le fun i _ => ha i)

end ValuationTower_3

set_option maxHeartbeats 800000 in
open ValuationTower_3 Finset in
theorem valuation_field_criterion_8 : valuation_conductor_bound := by
  intro hN hM hC _ hB hL L Ω _ _ _ t hb N
  have left_mul_linear_map := hM L Ω t hb
  obtain ⟨cur, π, πs, h_loc_7544, h_loc_19508, h_arg_6291, -⟩ := left_mul_linear_map.exists_finsupp_finite_place_exponents N
  have fin := N.2
  have com_109 : (0 : ℝ) < finrank L⟮t⟯ N.1 := Nat.cast_pos.2 finrank_pos
  refine ⟨(prime_matrix_condition_of_siegel_geometry L N.1 + 1) / finrank L⟮t⟯ N.1, fun V _ _ ν r e tendsto_inv_pow_at_top_zero li ⟨rat, weighted_monomial_mem⟩ ad => ?_⟩
  obtain ⟨-, mv, -, dependent_map_iff⟩ := hB L Ω t hb V V V ν r e ad li
  let B : AbsoluteValueExtensionPoint L t → ℤ → ℝ≥0 := fun b m => ⟨Real.exp (-(m * b.exists_adjoin_coeffs_of_valuation_cover N)), (Real.exp_pos _).le⟩
  have h_le_5680 : ∀ b m, eta_100 (B b m) = m * b.exists_adjoin_coeffs_of_valuation_cover N := fun b m => by
    change -Real.log (Real.exp _) = _
    rw [Real.log_exp, neg_neg]
  have ge : ∀ (b : AbsoluteValueExtensionPoint L t) m (x : N.1), (π b).finrank_le_sum_local_contributions m x ↔ b.1 x ≤ B b m := fun b m x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp [Place_1.finrank_le_sum_local_contributions]
    have h1 : (0 : ℝ) < b.1 x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (b.1.ne_zero_iff.2 (by simpa using h)))
    rw [(π b).filtration_iff_le_valuation h, ← NNReal.coe_le_coe, show (B b m : ℝ) = Real.exp _ from rfl,
      ← Real.log_le_iff_le_exp h1, le_neg, ← eta_100, h_loc_19508, mul_le_mul_iff_left₀ (left_mul_linear_map.eventually_norm_sub_fderiv_le_second_variable N b).1, Int.cast_le]
  have comb : ∀ (a : Fin r → Ω) (g : Matrix (Fin r) (Fin r) Ω),
      ∑ i, a i • ∑ j, g i j • e j = ∑ j, (∑ i, a i * g i j) • e j := fun a g => by
    simp only [smul_sum, smul_smul, sum_smul]
    exact sum_comm
  have loc : ∀ P : Place_1 L N.1, ∃ (l : Fin r → (Fin r → N.1) →ₗ[N.1] N.1) (o : Fin r → ℤ),
      (∀ a m, (∀ i, P.finrank_le_sum_local_contributions m (a i)) → ∀ i, P.finrank_le_sum_local_contributions m (l i a)) ∧ ∀ b, π b = P →
        eta_100 (compact_chart_density_gluing Ω (ν b) e) = -(∑ i, o i : ℤ) * b.exists_adjoin_coeffs_of_valuation_cover N ∧
        ∀ a m, (∀ i, P.finrank_le_sum_local_contributions (m + o i) (l i a)) → ν b (∑ i, (a i : Ω) • e i) ≤ B b m := fun P => by
    obtain ⟨b, rfl⟩ := πs P
    obtain ⟨g, g1, g2⟩ := weighted_monomial_mem b
    obtain ⟨g, rfl⟩ : ∃ g' : Matrix (Fin r) (Fin r) N.1, (algebraMap N.1 Ω).mapMatrix g' = g :=
      ⟨fun i j => ⟨_, g1 i j⟩, rfl⟩
    obtain ⟨d0, l, c, c0, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := det_ne_zero_and_exists_bounded_forms (b.1.comap (algebraMap N.1 Ω)) (hN _ _ _ _)
      (fun a => ν b (∑ i, (a i : Ω) • e i)) g fun a => by
        refine Eq.trans (congrArg (ν b) ?_) (g2 fun i => a i)
        rw [comb]
        simp [Finset.sum_apply]
    refine ⟨l, fun i => (π b).valuation_pow_degree_le_of_total_degree_le (c i), fun a m h i => (ge _ _ _).2 (s2 a _ (fun i => (ge _ _ _).1 (h i)) i),
      fun b' h => ?_⟩
    have sta_101 := (h_loc_7544 b b').1 h.symm
    obtain ⟨γ, hγ⟩ := left_mul_linear_map.conj N b b' sta_101
    have hu : b'.exists_adjoin_coeffs_of_valuation_cover N = b.exists_adjoin_coeffs_of_valuation_cover N := by
      obtain ⟨z, hz⟩ := hC.algebraic_extension_condition_3 L N.1 (π b)
      simpa [h, hz] using (h_loc_19508 b' z).symm.trans ((congrArg eta_100 (sta_101 z z.2).symm).trans (h_loc_19508 b z))
    refine ⟨?_, fun a m ha => ?_⟩
    · rw [(chart_density_ratio_bound b'.1 (hN _ _ _ _) (g := (algebraMap N.1 Ω).mapMatrix g) (by
        rw [← RingHom.map_det]; exact (_root_.map_ne_zero _).2 d0) fun a => by
          rw [comb, rat γ b b' hγ]
          simp only [map_sum, map_mul, hγ (a _), RingHom.mapMatrix_apply, Matrix.map_apply, AlgEquiv.commutes]
          exact (congrArg (ν b) (comb _ _).symm).trans (g2 fun i => γ (a i))).1, ← RingHom.map_det, hu,
        Int.cast_sum, neg_mul, sum_mul]
      exact congrArg _ (((congrArg eta_100 (sta_101 _ g.det.2).symm).trans s1).trans (sum_congr rfl fun i _ => h_loc_19508 b _))
    · rw [rat γ b b' hγ, show B b' m = B b m from NNReal.eq (congrArg (fun x => Real.exp (-(m * x))) hu)]
      refine (le_of_eq (congrArg (ν b) (sum_congr rfl fun i _ => congrArg (· • e i) (γ.commutes (a i))))).trans
        (mul_vec_eq_zero_of_det_ne_zero a _ fun i => (ge b m (l i a / c i)).1 ?_)
      simpa [div_eq_mul_inv] using (π b).place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (ha i) (.inr ((π b).valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 (c0 i)).ge)
  choose l o l1 exists_square_decomposition_of_quartic using loc
  obtain ⟨s, hs⟩ := left_mul_linear_map.finite N _ dependent_map_iff
  obtain ⟨P₀⟩ := (hC.algebraic_field_condition_1 L N.1).nonempty
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset (Place_1 L N.1), P₀ ∈ S ∧ ∀ b, π b ∉ S → valued_family_condition b.1 (ν b) e :=
    ⟨insert P₀ (s.image π), mem_insert_self _ _, fun b h => (hs b).resolve_right fun ⟨b', h1, h2⟩ =>
      h (mem_insert_of_mem (mem_image.2 ⟨b', h1, ((h_loc_7544 b b').2 h2).symm⟩))⟩
  have ind : ∀ {R : Type} [AddCommMonoid R] (f : Place_1 L N.1 → R) P,
      (∑ Q ∈ S, Finsupp.single Q (f Q)) P = if P ∈ S then f P else 0 := fun f P => by
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have tot : ∀ {R : Type} [AddCommMonoid R] (f : Place_1 L N.1 → R),
      (∑ Q ∈ S, Finsupp.single Q (f Q)).sum (fun _ x => x) = ∑ Q ∈ S, f Q := fun f => by
    rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp
  have dA : weighted_subspace_height ν (.span Ω (Set.range e)) = -(∑ P ∈ S, ∑ i, o P i : ℤ) / finrank L⟮t⟯ N.1 := by
    rw [mv, Int.cast_sum, ← sum_neg_distrib, ← tot, ← (h_arg_6291 _).2]
    refine congrArg mul_volume_ball_le_lintegral_of_circle_average (funext fun b => ?_)
    rw [ind]
    split_ifs with h
    · exact (exists_square_decomposition_of_quartic _ b rfl).1
    · simpa [Matrix.one_apply, multiplier_one] using congrArg eta_100 ((hN Ω V V b.1).log_derivative_eq_derivative_mul_inv_prod _ _ _ 1 (S1 b h))
  generalize hD : ∑ P ∈ S, ∑ i, o P i = D at dA
  have r1 : (0 : ℤ) < r := by exact_mod_cast tendsto_inv_pow_at_top_zero
  have n1 := Int.mul_ediv_self_le (x := -D - r * prime_matrix_condition_of_siegel_geometry L N.1) r1.ne'
  have power_growth_estimate_of_le_pow := Int.lt_mul_ediv_self_add (x := -D - r * prime_matrix_condition_of_siegel_geometry L N.1) r1
  generalize (-D - r * prime_matrix_condition_of_siegel_geometry L N.1) / r = n at n1 power_growth_estimate_of_le_pow
  obtain ⟨c, c1, c2⟩ : ∃ c : ℤ, 2 * prime_matrix_condition_of_siegel_geometry L N.1 ≤ c ∧
      ∀ p ∈ S ×ˢ univ, 0 ≤ c + (Finsupp.single P₀ n p.1 + o p.1 p.2) := by
    obtain ⟨c, hc⟩ := ((S ×ˢ univ).image fun p => -(Finsupp.single P₀ n p.1 + o p.1 p.2)).exists_le
    exact ⟨max _ c, le_max_left _ _, fun p hp => by have := hc _ (mem_image_of_mem _ hp); omega⟩
  let E : CartierDivisor L N.1 := ∑ Q ∈ S, .single Q c
  have deriv_adjoint_exponential : E.finrank_adjoin_le_card_of_galois_labels = S.card * c := (tot _).trans (by simp)
  have paired_coordinate_locus_1 : (1 : ℤ) ≤ S.card := by exact_mod_cast card_pos.2 ⟨_, S0⟩
  have rk := hC.field_algebra_condition_16 L N.1 E (by nlinarith)
  have := hC.field_algebra_condition_18 L N.1 E
  have : Module.Free L (galois_double_theta_translate L E) := .of_divisionRing L _
  have mem : ∀ (u : Fin r → galois_double_theta_translate L E) i (P : Place_1 L N.1), P.finrank_le_sum_local_contributions (-if P ∈ S then c else 0) (u i).1 := fun u i P =>
    ind (fun _ => c) P ▸ (hC.algebraic_extension_condition_1 _ _ _ _).1 (u i).2 P
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := nonneg_of_nonneg_on_cuts hC (X := Fin r → galois_double_theta_translate L E) (fun p : Place_1 L N.1 × Fin r => p.1)
    (fun p => (l p.1 p.2).restrictScalars L ∘ₗ (galois_double_theta_translate L E).subtype.compLeft (Fin r)) (-c)
    (fun p => (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat) (S ×ˢ univ) fun p hp u =>
      l1 _ _ _ (fun i => by simpa [(mem_product.1 hp).1] using mem u i p.1) _
  have lie_102 : ((∑ p ∈ S ×ˢ univ, (c + (Finsupp.single P₀ n p.1 + o p.1 p.2)).toNat : ℕ) : ℤ) =
      r * (S.card * c) + r * n + D := by
    rw [Nat.cast_sum, sum_congr rfl fun p hp => Int.toNat_of_nonneg (c2 p hp), sum_product, ← hD]
    simp [sum_add_distrib, Finsupp.single_apply, S0]
    ring
  obtain ⟨u, hu, u0⟩ := U.exists_mem_ne_zero_of_ne_bot (by
    rintro rfl
    rw [finrank_bot, zero_add, finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      ← Nat.cast_le (α := ℤ), lie_102, Nat.cast_mul, rk, deriv_adjoint_exponential] at u1
    linarith)
  have m : ∑ i, ((u i).1 : Ω) • e i ∈ Submodule.span Ω (Set.range e) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have z : ∑ i, ((u i).1 : Ω) • e i ≠ 0 := fun h => u0 (funext fun i => by
    simpa using Fintype.linearIndependent_iff.1 li _ h i)
  obtain ⟨s1, m1⟩ := h_arg_6291 (.single P₀ n)
  refine ⟨_, m, z, le_trans ?_ (left_mul_linear_map.valuation_extension_condition_77.mono left_mul_linear_map.both s1 (hL L Ω t hb V V V ν _ _ ad m z).1 fun b => ?_)⟩
  · have r2 : (0 : ℝ) < r := by exact_mod_cast tendsto_inv_pow_at_top_zero
    have polynomial_bound_by_sixth_power : (-D - r * prime_matrix_condition_of_siegel_geometry L N.1 : ℝ) < r * n + r := by exact_mod_cast power_growth_estimate_of_le_pow
    rw [m1, dA, Finsupp.sum_single_index rfl, div_right_comm, ← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ((div_le_iff₀ r2).2 ?_)) com_109.le
    linarith
  · have pos : 0 < ν b (∑ i, ((u i).1 : Ω) • e i) := pos_iff_ne_zero.2 fun h => z (by
      obtain ⟨r', f, f1, f2⟩ := ad.1 b
      obtain ⟨a, ha⟩ := valued_family_condition.mem_span_of_valuation_tests _ (f1.ge m)
      have := ((f2 a).symm.trans (congrArg (ν b) ha.symm)).trans h
      rw [ha]
      exact sum_eq_zero fun i _ => by
        rw [b.1.zero_iff.1 (le_zero_iff.1 ((le_sup (f := fun i => b.1 (a i)) (mem_univ i)).trans_eq this)), zero_smul])
    refine le_trans (le_of_eq ?_) (fin_104 pos (y := B b (Finsupp.single P₀ n (π b))) ?_)
    · simp [h_le_5680, Finsupp.single_apply]
    by_cases h : π b ∈ S
    · refine (exists_square_decomposition_of_quartic _ b rfl).2 (fun i => (u i).1) _ fun i => ?_
      have h1 := mem_product.2 (show (π b, i).1 ∈ S ∧ (π b, i).2 ∈ univ from ⟨h, mem_univ i⟩)
      have := mem_subfield_of_algebraic_sequence _ h1 u hu
      rwa [Int.toNat_of_nonneg (c2 _ h1), neg_add_cancel_left] at this
    · rw [S1 b h, Finsupp.single_eq_of_ne (show π b ≠ P₀ from fun e => h (e ▸ S0))]
      exact Finset.sup_le fun i _ => (ge _ _ _).1 (by simpa [h] using mem u i (π b))

end w_arith.IntermediateFieldIndependence_2
