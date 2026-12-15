module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

namespace weierstrass_pole_condition_3

open Filter Topology

noncomputable def exists_common_polynomial_denominator (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

lemma meromorphic_denominator : Meromorphic (exists_common_polynomial_denominator W L) := by
  unfold exists_common_polynomial_denominator
  fun_prop

lemma denominator_analytic_off_lattice {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (exists_common_polynomial_denominator W L) z := by
  have h₁ := L.analyticOnNhd_derivWeierstrassP z hz
  have h₂ := L.analyticOnNhd_weierstrassP z hz
  unfold exists_common_polynomial_denominator
  fun_prop

lemma order_denominator_at_zero : meromorphicOrderAt (exists_common_polynomial_denominator W L) 0 = -3 := by
  have hP : meromorphicOrderAt L.weierstrassP 0 = -2 := L.order_weierstrassP 0 (zero_mem _)
  have hP' : meromorphicOrderAt L.derivWeierstrassP 0 = ((-3 : ℤ) : WithTop ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv (by norm_num) (by rw [hP]; norm_num)
  have hA : (-2 : WithTop ℤ) ≤ meromorphicOrderAt ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP) 0 := by
    classical
    rw [meromorphicOrderAt_smul (by fun_prop) (by fun_prop), meromorphicOrderAt_const, hP]
    split_ifs <;> simp
  have hB : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 :=
    analyticAt_const.meromorphicOrderAt_nonneg
  have h_mem_588 : ((-3 : ℤ) : WithTop ℤ) < meromorphicOrderAt
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 := by
    refine lt_of_lt_of_le ?_ (meromorphicOrderAt_add (by fun_prop) (by fun_prop))
    have h₃₂ : ((-3 : ℤ) : WithTop ℤ) < -2 := WithTop.coe_lt_coe.2 (by norm_num : (-3 : ℤ) < -2)
    have h_loc_9667 : (-2 : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.2 (by norm_num : (-2 : ℤ) ≤ 0)
    exact lt_of_lt_of_le h₃₂ (le_min hA (h_loc_9667.trans hB))
  have hsplit : exists_common_polynomial_denominator W L = L.derivWeierstrassP +
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) := by
    ext z
    simp only [exists_common_polynomial_denominator, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hsplit, meromorphicOrderAt_add_eq_left_of_lt (by fun_prop) (hP' ▸ h_mem_588), hP']
  rfl

lemma uniformization_eq_neg_two_smul_inv {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrass_uniformization W L z = ((-2 : ℂ) • (exists_common_polynomial_denominator W L)⁻¹) z := by
  simp [weierstrass_uniformization, hz, exists_common_polynomial_denominator, div_eq_mul_inv]

lemma uniformization_eventually_eq_inv (x : ℂ) : weierstrass_uniformization W L =ᶠ[𝓝[≠] x] (-2 : ℂ) • (exists_common_polynomial_denominator W L)⁻¹ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hzx hz
  exact uniformization_eq_neg_two_smul_inv W L fun h ↦ hz ⟨h, hzx⟩

lemma meromorphic_uniformization : Meromorphic (weierstrass_uniformization W L) := fun x ↦
  ((meromorphic_denominator W L x).inv.const_smul (-2 : ℂ)).congr (uniformization_eventually_eq_inv W L x).symm

lemma order_uniformization_eq_neg (x : ℂ) :
    meromorphicOrderAt (weierstrass_uniformization W L) x = -meromorphicOrderAt (exists_common_polynomial_denominator W L) x := by
  rw [meromorphicOrderAt_congr (uniformization_eventually_eq_inv W L x),
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num), meromorphicOrderAt_inv]

lemma uniformization_add_period {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    weierstrass_uniformization W L (z + l) = weierstrass_uniformization W L z := by
  have h₁ : L.weierstrassP (z + l) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h₂ : L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
    L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  have h₃ : z + l ∈ L.lattice ↔ z ∈ L.lattice := Submodule.add_mem_iff_left (p := L.lattice) hl
  by_cases hz : z ∈ L.lattice
  · simp [weierstrass_uniformization, hz, h₃.2 hz]
  · simp [weierstrass_uniformization, hz, mt h₃.1 hz, h₁, h₂]

lemma denominator_meromorphic_order_ne_top (x : ℂ) : meromorphicOrderAt (exists_common_polynomial_denominator W L) x ≠ ⊤ :=
  MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    ((meromorphic_denominator W L).meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ x)
    (by rw [order_denominator_at_zero]; exact WithTop.coe_ne_top)

lemma countable_coincidences_of_nonperiod {l : ℂ} (hl : l ∉ L.lattice) :
    {z | weierstrass_uniformization W L (z + l) = weierstrass_uniformization W L z}.Countable := by
  have hf := meromorphic_uniformization W L
  have h_loc_23375 : Meromorphic (weierstrass_uniformization W L ∘ (· + l) - weierstrass_uniformization W L) :=
    (Meromorphic.meromorphic_comp_add_const_iff_meromorphic.2 hf).sub hf
  have h₀ : meromorphicOrderAt (weierstrass_uniformization W L ∘ (· + l) - weierstrass_uniformization W L) 0 ≠ ⊤ := by
    intro htop
    have heq : weierstrass_uniformization W L ∘ (· + l) =ᶠ[𝓝[≠] 0] weierstrass_uniformization W L := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with z hz
      simpa [sub_eq_zero] using hz
    have h₁ := meromorphicOrderAt_congr heq
    rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
      order_uniformization_eq_neg, order_uniformization_eq_neg, order_denominator_at_zero] at h₁
    have hnn := (denominator_analytic_off_lattice W L hl).meromorphicOrderAt_nonneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (denominator_meromorphic_order_ne_top W L l)
    rw [← hn] at h₁ hnn
    have h₂ : -n = (3 : ℤ) := by
      apply WithTop.coe_injective
      change -(n : WithTop ℤ) = ((3 : ℤ) : WithTop ℤ)
      rw [h₁]
      norm_num
    have h₃ : (0 : ℤ) ≤ n := by exact_mod_cast hnn
    omega
  have szp_100 : ∀ u ∈ Set.univ, meromorphicOrderAt (weierstrass_uniformization W L ∘ (· + l) - weierstrass_uniformization W L) u ≠ ⊤ :=
    fun u _ ↦ MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (h_loc_23375.meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) h₀
  have h_mem_2244 := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
    (h_loc_23375.meromorphicOn (s := Set.univ)) szp_100
  have h_loc_18314 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin
      (s := {z | (weierstrass_uniformization W L ∘ (· + l) - weierstrass_uniformization W L) z = 0}) (U := Set.univ)
      h_mem_2244)
  simpa [sub_eq_zero] using h_loc_18314

end weierstrass_pole_condition_3

theorem weierstrass_pole_condition : weierstrass_pole_condition_3 := fun W L ↦
  ⟨weierstrass_pole_condition_3.meromorphic_uniformization W L, fun _ hl z ↦ weierstrass_pole_condition_3.uniformization_add_period W L hl z,
    fun _ hl ↦ weierstrass_pole_condition_3.countable_coincidences_of_nonperiod W L hl⟩

end Corollaries_1
