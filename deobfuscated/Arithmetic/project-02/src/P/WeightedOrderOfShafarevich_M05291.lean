import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



section h_arg_8172
open AlgebraicGeometry CategoryTheory Topology

lemma unit_at_mul {X : Scheme.{0}} [IsIntegral X] {z : X} {f g : X.functionField}
    (hf : is_unit_at z f) (hg : is_unit_at z g) : is_unit_at z (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, Subring.mul_mem _ hf.2.1 hg.2.1, by
    rw [mul_inv]; exact Subring.mul_mem _ hf.2.2 hg.2.2⟩

lemma is_unit_at_pow_1 {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField}
    (hf : is_unit_at z f) (n : ℕ) : is_unit_at z (f ^ n) :=
  ⟨pow_ne_zero _ hf.1, Subring.pow_mem _ hf.2.1 _, by
    rw [← inv_pow]; exact Subring.pow_mem _ hf.2.2 _⟩

lemma pow_div_pow_eq_div_pow {K : Type*} [Field K] {M m : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (s c : K) :
    s ^ (M / m) / c ^ M = (s / c ^ m) ^ (M / m) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm, div_pow, pow_mul]

lemma div_pow_eq_mul_ratio_pow {K : Type*} [Field K] (s a b : K) (m : ℕ) (ha : a / b ≠ 0) :
    s / b ^ m = s / a ^ m * (a / b) ^ m := by
  have h_mem_2362 : a ≠ 0 := (div_ne_zero_iff.mp ha).1
  rw [div_pow, div_mul_div_comm, mul_comm (a ^ m) _, mul_div_mul_right _ _ (pow_ne_zero _ h_mem_2362)]

theorem weighted_polynomial_bound_of_valuation (hU : number_field_valuation_condition_4) : WeightedPolynomialBound := by
  intro X T _ _ π c O hc hg hO
  choose m hm V s hV hreg hunit using hg
  have h_loc_18154 : ∀ y, ∃ V' : T.Opens, V' ∈ T.affineOpens ∧ π y ∈ V' ∧ V' ≤ V y :=
    fun y =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (hV y)
  choose V' h_arg_1212 h_arg_2651 h_arg_5117 using h_loc_18154
  have hnb : ∀ y, ∃ W : X.Opens, y ∈ W ∧ W ≤ O y ∧ W ≤ π ⁻¹ᵁ V' y ∧
      ∀ z ∈ W, is_unit_at z (s y / c z ^ m y) := by
    intro y
    obtain ⟨N, h_loc_21682, h_loc_4955, h_le_2894⟩ := mem_nhds_iff.mp (hc y)
    have hUo : IsOpen {z : X | is_unit_at z (s y / c y ^ m y)} :=
      ((hU X).1 (s y / c y ^ m y)).2.1
    refine ⟨⟨((O y : Set X) ∩ π ⁻¹' (V' y : Set T)) ∩
        (N ∩ {z | is_unit_at z (s y / c y ^ m y)}),
      ((O y).isOpen.inter ((V' y).isOpen.preimage π.continuous)).inter (h_loc_4955.inter hUo)⟩,
      ⟨⟨hO y, h_arg_2651 y⟩, h_le_2894, hunit y⟩, fun z hz => hz.1.1, fun z hz => hz.1.2, ?_⟩
    intro z hz
    have h1 : is_unit_at z (c y / c z) := h_loc_21682 hz.2.1
    rw [div_pow_eq_mul_ratio_pow (s y) (c y) (c z) (m y) h1.1]
    exact unit_at_mul hz.2.2 (is_unit_at_pow_1 h1 _)
  choose W h_loc_1835 h_mem_566 hWV h_le_4685 using hnb
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen.mem_nhds (h_loc_1835 y))
  have hdvd : ∀ y ∈ t, m y ∣ ∏ x ∈ t, m x := fun y hy => Finset.dvd_prod_of_mem m hy
  refine ⟨∏ x ∈ t, m x, Finset.prod_pos (fun y _ => hm y), t.card,
    fun i => W (t.equivFin.symm i), fun i => V' (t.equivFin.symm i),
    fun i => s (t.equivFin.symm i) ^ ((∏ x ∈ t, m x) / m (t.equivFin.symm i)), ?_, ?_⟩
  · refine eq_top_iff.mpr fun z _ => ?_
    have hz : z ∈ ⋃ x ∈ t, (W x : Set X) := by rw [ht]; trivial
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hzx
  · intro i
    have hi := hdvd _ (t.equivFin.symm i).2
    refine ⟨⟨_, h_mem_566 _⟩, hWV _, h_arg_1212 _, fun z hz => ?_, fun z hz => ?_⟩
    · rw [pow_div_pow_eq_div_pow (hm _) hi]
      exact Subring.pow_mem _ (hreg _ z (h_arg_5117 _ hz)) _
    · rw [pow_div_pow_eq_div_pow (hm _) hi]
      exact is_unit_at_pow_1 (h_le_4685 _ z hz) _

end h_arg_8172

theorem weighted_order_of_shafarevich : core_reduction_criterion := by
  intro _ hU
  exact weighted_polynomial_bound_of_valuation hU

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
