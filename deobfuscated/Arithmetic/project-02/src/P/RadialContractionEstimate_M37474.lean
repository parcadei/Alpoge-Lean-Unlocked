import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X]

private lemma boundary_flags_id {m : ℕ} (U : BoundaryClosedFlags X m) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

private lemma meromorphic_unit_at_cusp (hl : EquivariantRadialContraction) (h_loc_16461 : continuous_chart_condition_3) {m d : ℕ} {U : BoundaryClosedFlags X m} {y : X → Space_1 (d + 2)}
    {κ : X → ℝ} (hU : U.radial_contraction_condition) (hy : U.boundary_flag_compatible y) (hκ : U.ExponentialIntegrabilityBounds y κ) (v : ℤ × ℤ × ℤ) :
    U.IsMeromorphicUnitAtCusp (U.exists_simultaneous_valuation_witness y κ v) := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.germ_control_of_bounded_norm m X U hU
  have hψ := (h_loc_16461 m d X U y hU hy).1
  obtain ⟨c, hc⟩ := hκ.free
  have hme_109 : ∀ B, U.SeparatedBasisData B → U.IsMeromorphicUnitAtCusp B := fun B hB => Submodule.subset_span hB
  have h_loc_10452 : U.IsMeromorphicUnitAtCusp κ := by
    have : κ = (κ + (c : ℝ) • U.α) - (c : ℝ) • U.α := by abel
    rw [this]
    exact Submodule.sub_mem _ (hme_109 _ hc) (Submodule.smul_mem _ _ (hme_109 _ hα))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hme_109 _ hα))
    (Submodule.smul_mem _ _ (hme_109 _ hψ))) (Submodule.smul_mem _ _ h_loc_10452)

private lemma exists_differentiable_sections (hl : EquivariantRadialContraction) {m : ℕ} {U V : BoundaryClosedFlags X m} {J : X → ℂ} (hU : U.radial_contraction_and_connected)
    (hUV : U.has_unit_multiplier V J) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) {h : X → ℂ} (hh : h ∈ V.derivation_coordinate_valuation (φ - V.α)) :
    ∃ σ : Fin (m + 1) → X → ℂ, (∀ i, σ i ∈ U.derivation_coordinate_valuation φ) ∧ ∀ x ∈ V.Ω, sq_le_sum_norm_pow_sq σ x = ‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) := by
  obtain ⟨h_loc_23680, house_zero_2, C, hC⟩ := hh
  have h_loc_16538 : ∀ x, 0 ≤ exists_bounded_radical_certificate (V.p x) := fun x => Finset.sum_nonneg fun j _ => by positivity
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x, Real.exp (V.α x) = 1 + exists_bounded_radical_certificate (V.p x) := fun x => by
    unfold BoundaryClosedFlags.α
    rw [Real.exp_log]
    linarith [h_loc_16538 x]
  have h_loc_3471 : ∀ x ∈ V.Ω, ‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) ≤ C * Real.exp (φ x) := by
    intro x hx
    have h1 := hC x hx
    rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad, show φ x = (φ - V.α) x + V.α x by simp, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h_loc_18213 : ∀ i : Fin m, V.DifferentiablePointGerm fun x => V.p x i := by
    intro i O σ' hσ'
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).differentiable.differentiableOn).congr
      fun ξ hξ => ?_
    simp [(hσ'.2.2 ξ hξ).2]
  let f : Fin (m + 1) → X → ℂ := Fin.cons h (fun i x => h x * V.p x i)
  have eq_zero_of_rat_mul_integral : f 0 = h := rfl
  have pairing_sub_left : ∀ i : Fin m, f i.succ = fun x => h x * V.p x i := fun i => rfl
  have hfb : ∀ i, ∀ x ∈ V.Ω, ‖f i x‖ ^ 2 ≤ ‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)) := by
    intro i x hx
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [eq_zero_of_rat_mul_integral]
      nlinarith [h_loc_16538 x, sq_nonneg ‖h x‖]
    · rw [pairing_sub_left, norm_mul, mul_pow]
      have hj : ‖V.p x j‖ ^ 2 ≤ exists_bounded_radical_certificate (V.p x) :=
        Finset.single_le_sum (f := fun j => ‖V.p x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_mem_2149 : ∀ i, f i ∈ V.derivation_coordinate_valuation φ := by
    intro i
    refine ⟨?_, ?_, C, fun x hx => (hfb i x hx).trans (h_loc_3471 x hx)⟩
    · refine Fin.cases h_loc_23680 (fun j => ?_) i
      rw [pairing_sub_left]
      intro O σ' hσ'
      exact (h_loc_23680 O σ' hσ').mul (h_loc_18213 j O σ' hσ')
    · intro x hx
      refine Fin.cases (house_zero_2 x hx) (fun j => ?_) i
      simp [pairing_sub_left, house_zero_2 x hx]
  have ring_hom_ext_of_surjective_mod := fun i => (((hl.change m X U V J hU hUV).2.2.2 X id 1 (boundary_flags_id U)).2.2.2.2 φ hφ).2.1 (f i)
    (h_mem_2149 i)
  choose σ hσ h_arg_8452 using ring_hom_ext_of_surjective_mod
  refine ⟨σ, fun i => hσ i, fun x hx => ?_⟩
  have h_loc_12867 : ∀ i, σ i x = f i x := fun i => h_arg_8452 i hx
  simp only [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, h_loc_12867, Fin.sum_univ_succ, eq_zero_of_rat_mul_integral, pairing_sub_left, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

private lemma exists_ne_zero_on_subdomain (hl : EquivariantRadialContraction) {m : ℕ} {V T : BoundaryClosedFlags X m} {J : X → ℂ} (hV : V.radial_contraction_and_connected)
    (h_mem_1980 : V.has_unit_multiplier T J) {h : X → ℂ} (hh : V.DifferentiablePointGerm h) (hx : ∃ x ∈ V.Ω, h x ≠ 0) : ∃ x ∈ T.Ω, h x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, local_valuation_transfer_of_variable_family, -⟩ := hl.analytic_family_specialization_1 m X V hV.1
  obtain ⟨k, hk, h_arg_10121, -⟩ := h_mem_1980.2.2.1
  obtain ⟨x₀, hx₀⟩ := h_mem_1980.2.1
  rw [h_arg_10121] at hx₀ ⊢
  obtain ⟨h_mem_900, h_arg_5486⟩ := hx₀
  have h_loc_17519 := (local_valuation_transfer_of_variable_family hV.2.isPreconnected h hh hx).1 h_mem_900
  have h_cont_126 : ContinuousWithinAt k V.Ω x₀ := hcont k hk.1 x₀ h_mem_900
  have hmem : k ⁻¹' {0}ᶜ ∈ 𝓝[V.Ω] x₀ :=
    h_cont_126.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds h_arg_5486)
  obtain ⟨t, ht, polynomial_criterion_of_level_bounds⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨y, field_condition_of_dehomogenization_1, hyV, hy⟩ := mem_closure_iff_nhds.1 h_loc_17519 t ht
  exact ⟨y, ⟨hyV, polynomial_criterion_of_level_bounds ⟨field_condition_of_dehomogenization_1, hyV⟩⟩, hy⟩

private lemma positive_bound_of_nonzero {m l : ℕ} {T : BoundaryClosedFlags X m} {h q : X → ℂ} (hh : T.DifferentiablePointGerm h) (hq : T.DifferentiablePointGerm q)
    (tan_101 : ∀ x ∈ T.Ω, q x ≠ 0) {ψ : X → ℝ} {K : ℝ}
    (hb : ∀ x ∈ T.Ω, ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x)) (hx : ∃ x ∈ T.Ω, h x ≠ 0) :
    ∃ g ∈ T.derivation_coordinate_valuation ψ, g ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀, h_arg_2718⟩ := hx
  refine ⟨fun x => if x ∈ T.Ω then h x * (q x)⁻¹ ^ l else 0, ⟨?_, ?_, K, ?_⟩, ?_⟩
  · intro O σ hσ
    have hd : DifferentiableOn ℂ (fun ξ => h (σ ξ) * (q (σ ξ))⁻¹ ^ l) O :=
      (hh O σ hσ).mul (((hq O σ hσ).inv fun ξ hξ => tan_101 _ (hσ.2.2 ξ hξ).1).pow l)
    refine hd.congr fun ξ hξ => ?_
    simp [Function.comp, (hσ.2.2 ξ hξ).1]
  · intro x hx
    simp [hx]
  · intro x h_loc_6446
    have hQ : 0 < (‖q x‖ ^ 2) ^ l := pow_pos (pow_pos (norm_pos_iff.2 (tan_101 x h_loc_6446)) 2) l
    have e : ‖h x * (q x)⁻¹ ^ l‖ ^ 2 = ‖h x‖ ^ 2 / (‖q x‖ ^ 2) ^ l := by
      rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      ring
    simp only [h_loc_6446, ite_true]
    rw [e, div_le_iff₀ hQ]
    calc ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x) := hb x h_loc_6446
      _ = K * Real.exp (ψ x) * (‖q x‖ ^ 2) ^ l := by ring
  · intro h0
    have := congrFun h0 x₀
    simp [hx₀, h_arg_2718, tan_101 x₀ hx₀] at this

private lemma weighted_power_estimate {l c : ℕ} (hl : 0 < l) {a s u w q t C C₂ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h₁ : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) ≤ C * w)
    (h₂ : w * (1 + u) ≤ C₂ * (q * (1 + t))) :
    a ≤ (max C 0 * max C₂ 0) ^ l * q ^ l *
      Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) := by
  have hA : 0 ≤ a * (1 + s) := mul_nonneg ha (by linarith)
  have h_loc_20071 : Real.exp (Real.log (1 + u)) = 1 + u := Real.exp_log (by linarith)
  have h1s : Real.exp (Real.log (1 + s)) = 1 + s := Real.exp_log (by linarith)
  have h1t : Real.exp (Real.log (1 + t)) = 1 + t := Real.exp_log (by linarith)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hR : 0 ≤ (a * (1 + s)) ^ (l : ℝ)⁻¹ := Real.rpow_nonneg hA _
  have h3 : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) ≤
      max C 0 * max C₂ 0 * (q * (1 + t)) := by
    have e : Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) = Real.exp (c * Real.log (1 + u)) * (1 + u) := by
      rw [add_mul, one_mul, Real.exp_add, h_loc_20071]
    rw [e, ← mul_assoc]
    calc (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) * (1 + u)
        ≤ (max C 0 * w) * (1 + u) :=
          mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
            (by linarith)
      _ = max C 0 * (w * (1 + u)) := by ring
      _ ≤ max C 0 * (max C₂ 0 * (q * (1 + t))) :=
          mul_le_mul_of_nonneg_left
            (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hq (by linarith)))) hC
      _ = max C 0 * max C₂ 0 * (q * (1 + t)) := by ring
  have h4 := pow_le_pow_left₀ (mul_nonneg hR (Real.exp_pos _).le) h3 l
  rw [mul_pow, Real.rpow_inv_natCast_pow hA (by omega), ← Real.exp_nat_mul] at h4
  have hE : 0 < Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have projection_relations_vanish : Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) =
      (1 + t) ^ l / (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s)) := by
    rw [show (l : ℝ) * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s) =
        l * Real.log (1 + t) - (l * ((c + 1 : ℝ) * Real.log (1 + u)) + Real.log (1 + s)) by ring,
      Real.exp_sub, Real.exp_add, h1s, Real.exp_nat_mul, h1t]
  rw [projection_relations_vanish, ← mul_div_assoc, le_div_iff₀ hE]
  calc a * (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s))
      = a * (1 + s) * Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) := by ring
    _ ≤ (max C 0 * max C₂ 0 * (q * (1 + t))) ^ l := h4
    _ = (max C 0 * max C₂ 0) ^ l * q ^ l * (1 + t) ^ l := by
      rw [mul_pow (max C 0 * max C₂ 0), mul_pow q, ← mul_assoc]

private lemma meromorphic_condition_transport (hl : EquivariantRadialContraction) {n : ℕ} {V W : BoundaryClosedFlags X (n + 1)} (hV : V.radial_contraction_condition) (hW : W.radial_contraction_condition)
    (hp : W.p = V.p) (h_mem_2487 : W.Ω ⊆ V.Ω) (eva_108 : V.Ω.Nonempty) (exists_weighted_homogeneous_monic_relation : W.finrank_adjoin_le_card_of_galois_labels = V.finrank_adjoin_le_card_of_galois_labels) {φ : X → ℝ}
    (hφ : V.IsMeromorphicUnitAtCusp φ) : W.flag_functional φ = V.flag_functional φ := by
  have hpos : 1 ≤ V.finrank_adjoin_le_card_of_galois_labels := by
    obtain ⟨x, hx⟩ := eva_108
    have hcard := (hl.analytic_family_specialization_1 (n + 1) X V hV).2.1 (V.p x) (hV.2.1 x hx)
    have hfin : (V.exists_nearby_value_with_bounded_finset (V.p x)).Finite := hV.2.2.2 _
    have hmem : x ∈ V.exists_nearby_value_with_bounded_finset (V.p x) := ⟨hx, rfl⟩
    rw [← hcard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨x, hmem⟩).ne'
  have exi_115 : ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, (W.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective φ = (V.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective φ := by
    filter_upwards [(hl.line n).2.2.2.2.2 X V hV, (hl.line n).2.2.2.2.2 X W hW] with L h_loc_21044 residue_constant_3
    obtain ⟨h_loc_16063, h_arg_11309, -, -, -, h_arg_2808, -, -⟩ := h_loc_21044
    obtain ⟨h_loc_18551, h_arg_11168, -⟩ := residue_constant_3
    obtain ⟨a, c, hac⟩ := ((hl.degree X (V.exists_branched_fibers_and_pullback L) h_loc_16063).2.2.2.2 φ (h_arg_2808 φ hφ)).1
    refine (hl.degree X (W.exists_branched_fibers_and_pullback L) h_loc_18551).1 φ _ ⟨a, c, fun s hs hsa => ?_⟩
    have hsub : (W.exists_branched_fibers_and_pullback L).exists_nearby_value_with_bounded_finset s ⊆ (V.exists_branched_fibers_and_pullback L).exists_nearby_value_with_bounded_finset s := by
      rintro x ⟨⟨hxW, hxL⟩, hxs⟩
      refine ⟨⟨h_mem_2487 hxW, ?_⟩, ?_⟩
      · rw [hp] at hxL; exact hxL
      · simp only [BoundaryClosedFlags.exists_branched_fibers_and_pullback, Set.mem_preimage, Set.mem_singleton_iff] at hxs ⊢
        rw [← hp]; exact hxs
    have h_le_5489 := (hl.analytic_family_specialization_1 1 X (W.exists_branched_fibers_and_pullback L) h_loc_18551).2.1 s hs
    have hne' : ((W.exists_branched_fibers_and_pullback L).exists_nearby_value_with_bounded_finset s).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [h_le_5489, h_arg_11168, exists_weighted_homogeneous_monic_relation]; omega
    obtain ⟨z, hz⟩ := hne'
    have hzV := hsub hz
    have h_le_1103 : MvPolynomial.eval s (V.exists_branched_fibers_and_pullback L).Δ ≠ 0 := by
      have h1 := h_loc_16063.2.1 z hzV.1
      have h2 : (V.exists_branched_fibers_and_pullback L).p z = s := hzV.2
      rwa [h2] at h1
    have h_loc_15206 := (hl.analytic_family_specialization_1 1 X (V.exists_branched_fibers_and_pullback L) h_loc_16063).2.1 s h_le_1103
    have heq : (W.exists_branched_fibers_and_pullback L).exists_nearby_value_with_bounded_finset s = (V.exists_branched_fibers_and_pullback L).exists_nearby_value_with_bounded_finset s :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [h_le_5489, h_loc_15206, h_arg_11168, h_arg_11309, exists_weighted_homogeneous_monic_relation]) (h_loc_16063.2.2.2 s)
    rw [heq]
    exact hac s h_le_1103 hsa
  unfold BoundaryClosedFlags.flag_functional
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hb
    filter_upwards [hb, exi_115] with L h1 h2
    rw [← h2]; exact h1
  · intro hb
    filter_upwards [hb, exi_115] with L h1 h2
    rw [h2]; exact h1

theorem radial_contraction_estimate_1 : local_differentiability_of_four_term_relation := by
  intro hl h_mem_93 _ hvc h_loc_2874 qua_113 exi_115 h_loc_6271 h_loc_16461 n d X _ U y κ hD
  obtain ⟨h_loc_6472, -, hy, -, hcan⟩ := hD
  have hUs := h_loc_6472.1
  obtain ⟨c₀, hex⟩ := hcan.exact
  refine ⟨c₀ + 1, fun v V' l hlo_200 hbelow => ?_⟩
  obtain ⟨⟨J', hUV'⟩, h', hh', h_le_1659⟩ := hbelow
  have h_loc_22623 := meromorphic_unit_at_cusp hl h_loc_16461 hUs hy hcan v
  obtain ⟨-, -, -, -, -, -, h_loc_1831, -, htc⟩ := hl.germ_control_of_bounded_norm (n + 1) X U hUs
  have h_loc_21250 : ∀ {W : BoundaryClosedFlags X (n + 1)} {B}, W.SeparatedBasisData B → W.IsMeromorphicUnitAtCusp B := fun hB => Submodule.subset_span hB
  have h_loc_13285 : U.IsMeromorphicUnitAtCusp ((l : ℝ) • U.exists_simultaneous_valuation_witness y κ v) := Submodule.smul_mem _ _ h_loc_22623
  obtain ⟨h_arg_4209, h_arg_4883, h_arg_3830, -⟩ := hl.change (n + 1) X U V' J' h_loc_6472 hUV'
  obtain ⟨σ, hσ, h_loc_12867⟩ := exists_differentiable_sections hl h_loc_6472 hUV' (htc _ h_loc_13285).1 hh'
  obtain ⟨C, hC⟩ := hex v l (n + 2) σ hlo_200 hσ
  have hφ₀ : U.IsMeromorphicUnitAtCusp (U.exists_simultaneous_valuation_witness y κ v + (c₀ : ℝ) • U.α) :=
    Submodule.add_mem _ h_loc_22623 (Submodule.smul_mem _ _ (h_loc_21250 h_loc_1831))
  obtain ⟨r, W, hW, h_le_6269⟩ := (exi_115 (n + 1) X U _ hUs hφ₀).2
  have hdom : ∀ x ∈ U.Ω, sq_le_sum_norm_pow_sq σ x ^ (l : ℝ)⁻¹ * Real.exp (c₀ * U.α x) ≤ C * sq_le_sum_norm_pow_sq W x := by
    intro x hx
    obtain ⟨f, hf, hfb, hfx⟩ := hC x hx
    exact hfx.trans (h_le_6269 f C hf (fun z hz => by simpa using hfb z hz) x hx)
  have h_loc_18030 : ∀ x ∉ V'.Ω, h' x = 0 := hh'.2.1
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 h_le_1659
  have h_mem_321 : x₁ ∈ V'.Ω := by
    by_contra hx
    exact hx₁ (h_loc_18030 x₁ hx)
  obtain ⟨k', -, h_arg_10498, -⟩ := hUV'.2.2.1
  have h_le_6060 : V'.Ω ⊆ U.Ω := fun x hx => by rw [h_arg_10498] at hx; exact hx.1
  have h_ne_zero_699 : W ≠ 0 := by
    rintro rfl
    have h1 := hdom x₁ (h_le_6060 h_mem_321)
    have h_le_4414 : sq_le_sum_norm_pow_sq (0 : Fin r → X → ℂ) x₁ = 0 := by simp [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
    rw [h_le_4414, mul_zero, h_loc_12867 x₁ h_mem_321] at h1
    have hpos : 0 < ‖h' x₁‖ ^ 2 * (1 + exists_bounded_radical_certificate (V'.p x₁)) := by
      have : 0 ≤ exists_bounded_radical_certificate (V'.p x₁) := Finset.sum_nonneg fun i _ => by positivity
      have : 0 < ‖h' x₁‖ := norm_pos_iff.2 hx₁
      positivity
    have := mul_pos (Real.rpow_pos_of_pos hpos (l : ℝ)⁻¹) (Real.exp_pos (c₀ * U.α x₁))
    linarith
  obtain ⟨V, hM, C₂, h_arg_1368, h_arg_1956, hMb⟩ := h_loc_6271 (n + 1) r X U _ W h_loc_6472 hφ₀ hW h_ne_zero_699
  have h_loc_24645 : U.exists_simultaneous_valuation_witness y κ v + (c₀ : ℝ) • U.α + U.α = U.exists_simultaneous_valuation_witness y κ (v + (((c₀ + 1 : ℕ) : ℤ), 0, 0)) := by
    funext x
    simp only [BoundaryClosedFlags.exists_simultaneous_valuation_witness, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  rw [h_loc_24645] at h_arg_1368
  refine ⟨V, h_arg_1368, ?_⟩
  obtain ⟨⟨J, hUV⟩, -⟩ := h_arg_1368
  obtain ⟨h_loc_914, h_arg_11362, -, -⟩ := hl.change (n + 1) X U V J h_loc_6472 hUV
  obtain ⟨T, I, I', h_mem_894, h_mem_1980, h_arg_4755⟩ := h_mem_93 (n + 1) X U V V' J J' h_loc_6472 hUV hUV'
  obtain ⟨h_lt_1271, h_arg_12046, h_loc_10301, -⟩ := hl.change (n + 1) X V T I h_loc_914 h_mem_1980
  obtain ⟨-, -, h_arg_7533, -⟩ := hl.change (n + 1) X V' T I' h_arg_4209 h_arg_4755
  obtain ⟨T₂, I₂, -, h_arg_12834, h_le_6991, -⟩ := h_mem_93 (n + 1) X V' T T I' I' h_arg_4209 h_arg_4755 h_arg_4755
  obtain ⟨h_arg_10463, -, -, -⟩ := hl.change (n + 1) X T T₂ I₂ h_lt_1271 h_le_6991
  have hsub : ∀ {A B : BoundaryClosedFlags X (n + 1)} {K : X → ℂ}, A.has_unit_multiplier B K → B.Ω ⊆ A.Ω := by
    intro A B K hAB x hx
    obtain ⟨k, -, hk, -⟩ := hAB.2.2.1
    rw [hk] at hx
    exact hx.1
  have h_subset_108 : T₂.Ω ⊆ T.Ω := hsub h_le_6991
  have h_loc_11000 : T.Ω ⊆ V.Ω := hsub h_mem_1980
  have h_subset_29 : T.Ω ⊆ V'.Ω := hsub h_arg_4755
  have hVU : V.Ω ⊆ U.Ω := hsub hUV
  set c : ℕ := c₀ + 1 with hc
  set φ : X → ℝ := V.α - (c : ℝ) • U.α with hφ
  have h_loc_21258 : V.SeparatedBasisData V.α := by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.germ_control_of_bounded_norm (n + 1) X V h_loc_914.1
    exact h
  have h_ne_zero_883 : T.IsMeromorphicUnitAtCusp φ := Submodule.sub_mem _ (h_loc_21250 (h_arg_12046 _ h_loc_21258))
    (Submodule.smul_mem _ _ (h_loc_21250 (h_arg_12046 _ (h_arg_11362 _ h_loc_1831))))
  have h_loc_16256 : T.SeparatedBasisData U.α := h_arg_12046 _ (h_arg_11362 _ h_loc_1831)
  have h_loc_9698 : T₂.α = V'.α := by
    funext x
    simp only [BoundaryClosedFlags.α, h_arg_12834]
  have h_loc_8059 : V'.is_differentiable_function h' := by
    have h_loc_23446 : V'.IsMeromorphicUnitAtCusp ((l : ℝ) • U.exists_simultaneous_valuation_witness y κ v - V'.α) :=
      Submodule.sub_mem _ (h_arg_3830 _ h_loc_13285) (h_loc_21250 (by
        obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.germ_control_of_bounded_norm (n + 1) X V' h_arg_4209.1
        exact h))
    exact ((hl.module_condition (n + 1) X V' h_arg_4209.1).2 _ h_loc_23446).2.2.1 h' (Or.inr hh')
  have h_loc_12303 : T.is_differentiable_function h' := h_arg_4755.2.2.2.1 h' h_loc_8059
  have h_loc_2146 : T₂.is_differentiable_function h' := h_le_6991.2.2.2.1 h' h_loc_12303
  have h_loc_6523 : T₂.is_differentiable_function hM := h_le_6991.2.2.2.1 _ (h_mem_1980.2.2.2.1 _ (hUV.2.2.2.1 _ h_arg_1956))
  obtain ⟨x₂, hx₂, h_loc_14280⟩ := exists_ne_zero_on_subdomain hl h_arg_4209 h_arg_4755 h_loc_8059.1 ⟨x₁, h_mem_321, hx₁⟩
  obtain ⟨x₃, hx₃, h_arg_9974⟩ := exists_ne_zero_on_subdomain hl h_lt_1271 h_le_6991 h_loc_12303.1 ⟨x₂, hx₂, h_loc_14280⟩
  have hbound : ∀ x ∈ T₂.Ω, ‖h' x‖ ^ 2 ≤ (max C 0 * max C₂ 0) ^ l * (‖hM x‖ ^ 2) ^ l *
      Real.exp (((l : ℝ) • φ - T₂.α) x) := by
    intro x hx
    have h_loc_6446 := h_subset_108 hx
    have hxV := h_loc_11000 h_loc_6446
    have h_mem_206 := h_subset_29 h_loc_6446
    have hxU := hVU hxV
    have h1 := hdom x hxU
    rw [h_loc_12867 x h_mem_206] at h1
    have h2 := (hMb x hxV).2
    have hn : ∀ {k : ℕ} (z : Fin k → ℂ), 0 ≤ exists_bounded_radical_certificate z := fun z => Finset.sum_nonneg fun i _ => by positivity
    have h_loc_21736 : (‖h' x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V'.p x))) ^ (l : ℝ)⁻¹ * Real.exp (c₀ * Real.log (1 + exists_bounded_radical_certificate (U.p x))) ≤
        C * sq_le_sum_norm_pow_sq W x := h1
    have key := weighted_power_estimate (c := c₀) (a := ‖h' x‖ ^ 2) (s := exists_bounded_radical_certificate (V'.p x)) (u := exists_bounded_radical_certificate (U.p x)) (w := sq_le_sum_norm_pow_sq W x)
      (q := ‖hM x‖ ^ 2) (t := exists_bounded_radical_certificate (V.p x)) hlo_200 (sq_nonneg _) (hn _) (hn _) (hn _) (sq_nonneg _) (hn _) h_loc_21736 h2
    convert key using 3
    simp only [hφ, h_loc_9698, hc, BoundaryClosedFlags.α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨g, hg, hg0⟩ := positive_bound_of_nonzero h_loc_2146.1 h_loc_6523.1
    (fun x hx => ((hMb x (h_loc_11000 (h_subset_108 hx))).1)) hbound ⟨x₃, hx₃, h_arg_9974⟩
  have h_loc_20551 : T.rooted_direction_relation T₂ ((l : ℝ) • φ) := ⟨⟨I₂, h_le_6991⟩, g, hg, hg0⟩
  have h_le_8110 : (0 : ℝ) < l := by exact_mod_cast hlo_200
  have h_loc_8398 := qua_113 n X T T₂ φ U.α l (c : ℝ) h_lt_1271 h_ne_zero_883 h_loc_16256 h_le_8110 h_loc_20551
  have hφc : φ + (c : ℝ) • U.α = V.α := by simp [hφ]
  rw [hφc] at h_loc_8398
  have hα' : V'.IsMeromorphicUnitAtCusp V'.α := h_loc_21250 (by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.germ_control_of_bounded_norm (n + 1) X V' h_arg_4209.1
    exact h)
  have h_loc_17447 : T₂.finrank_adjoin_le_card_of_galois_labels = V'.finrank_adjoin_le_card_of_galois_labels := by
    have e1 := (h_loc_2874 n X T₂ h_arg_10463).2.1
    have e2 := (h_loc_2874 n X V' h_arg_4209).2.1
    have spe_100 := (hvc n X T T₂ I₂ V'.α h_lt_1271 h_le_6991 (h_arg_7533 _ hα')).1
    have finite_prime_condition_of_max_valuation_diff := (hvc n X V' T I' V'.α h_arg_4209 h_arg_4755 hα').1
    rw [h_loc_9698] at e1
    exact_mod_cast e1.symm.trans (spe_100.trans (finite_prime_condition_of_max_valuation_diff.trans e2))
  have h_le_1675 : T₂.flag_functional U.α = V'.flag_functional U.α :=
    meromorphic_condition_transport hl h_arg_4209.1 h_arg_10463.1 h_arg_12834 (h_subset_108.trans h_subset_29) hUV'.2.1 h_loc_17447 (h_loc_21250 (h_arg_4883 _ h_loc_1831))
  have integral_polynomial_hypothesis_of_aux_conditions := (hvc n X V T I V.α h_loc_914 h_mem_1980 (h_loc_21250 h_loc_21258)).1
  have eval_zero_combination_eq_sq := (h_loc_2874 n X V h_loc_914).2.1
  rw [h_loc_17447, h_le_1675, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq] at h_loc_8398
  exact h_loc_8398

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
