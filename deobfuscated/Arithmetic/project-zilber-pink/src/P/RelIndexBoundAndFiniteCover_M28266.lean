import P.ScaleDominates_M63191
import P.ArithmeticAction_M89826

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations.characters_agree_on_domain
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators MulAction

theorem rel_index_bound_and_finite_cover {G : Type} [Group G] {Γ : Subgroup G} {𝓗 : Set G} {p : ℕ} (hp : p.Prime) (nb : ScaleDominates Γ 𝓗 p) :
    (∀ β ∈ 𝓗, (Γ.comap (MulAut.conj β⁻¹).toMonoidHom).relIndex Γ ≤ p + 1) ∧ ∃ (ι : Type) (_ : Finite ι) (b : ι → G) (K : Subgroup Γ),
      K.Normal ∧ (∀ γ : Γ, (∀ i, (b i)⁻¹ * γ * b i ∈ Γ) → γ ∈ K) ∧ (∀ γ ∈ K, ∀ β ∈ 𝓗, β⁻¹ * γ.1 * β ∈ Γ) ∧ (p ∣ K.index →
        ∀ N : Subgroup Γ, N.Normal → ¬ p ∣ N.index → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ.1 * β' ∈ Γ) := by
  classical
  obtain ⟨h, S, cS, hS⟩ := nb
  let Ω : SubMulAction Γ (G ⧸ Γ) := ⟨QuotientGroup.mk '' 𝓗, by rintro γ _ ⟨β, b, rfl⟩; exact ⟨_, (h β b).2.1 γ γ.2, rfl⟩⟩
  have q : ∀ (γ : Γ) (β β' : G), γ • (β' : G ⧸ Γ) = β ↔ β⁻¹ * γ * β' ∈ Γ := fun γ β β' => by
    rw [eq_comm, mul_assoc]; exact QuotientGroup.eq
  have sub : (Ω : Set (G ⧸ Γ)) ⊆ (S.image (QuotientGroup.mk : G → G ⧸ Γ) : Finset _) := by
    rintro _ ⟨β, b, rfl⟩
    obtain ⟨t, ht, e⟩ := hS β b
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, ht, QuotientGroup.eq.2 e⟩)
  have fin : (Ω : Set (G ⧸ Γ)).Finite := (Finset.finite_toSet _).subset sub
  have c : (Ω : Set (G ⧸ Γ)).ncard ≤ p + 1 :=
    (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans cS)
  haveI : Fintype Ω := fin.fintype
  have c' : Fintype.card Ω ≤ p + 1 := (Nat.card_eq_fintype_card (α := Ω)).symm.trans_le c
  choose b hb antilinear_part_eq using fun ω : Ω => ω.2
  refine ⟨fun β m => ?_, Ω, inferInstance, b, (toPermHom Γ Ω).ker, inferInstance, fun γ a => Equiv.ext fun ω => Subtype.ext ?_,
    fun γ a β m => (q _ _ _).1 (congrArg Subtype.val (DFunLike.congr_fun a (⟨β, β, m, rfl⟩ : Ω))), fun d N n nd β m β' m' => ?_⟩
  · rw [Subgroup.relIndex, show Subgroup.subgroupOf _ Γ = stabilizer Γ (β : G ⧸ Γ) from Subgroup.ext fun γ => by
      rw [mem_stabilizer_iff, q]; simp [Subgroup.mem_subgroupOf], index_stabilizer]
    exact (Set.ncard_le_ncard (by rintro _ ⟨γ, rfl⟩; exact Ω.smul_mem γ ⟨β, m, rfl⟩) fin).trans c
  · show γ • ω.1 = ω.1
    rw [← antilinear_part_eq ω, q]; exact a ω
  haveI := Fact.mk hp
  rw [Subgroup.index_ker] at d
  obtain ⟨⟨_, γ, rfl⟩, o⟩ := exists_prime_orderOf_dvd_card' p d
  rw [← Subgroup.orderOf_coe] at o
  have coordinate_bounds_double_dim := N.pow_index_mem γ
  have o' : orderOf (toPermHom Γ Ω (γ ^ N.index)) = p := by
    rw [map_pow, Nat.Coprime.orderOf_pow (by rw [o]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 nd), o]
  generalize γ ^ N.index = g at coordinate_bounds_double_dim o'
  have exists_residue_unit_generator := Equiv.Perm.isCycle_of_prime_order (o' ▸ hp : (orderOf (toPermHom Γ Ω g)).Prime)
    (((Finset.card_le_univ _).trans c').trans_lt (by have := hp.two_le; omega))
  have one : ∀ ω ω' : Ω, g • ω = ω → g • ω' = ω' → ω = ω' := fun ω ω' a a' =>
    Finset.card_le_one.1 (show (toPermHom Γ Ω g).supportᶜ.card ≤ 1 by rw [Finset.card_compl, ← exists_residue_unit_generator.orderOf, o']; omega) ω
      (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a)) ω' (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a'))
  have mv : ∀ ω : Ω, ∃ a ∈ N, g • a • ω ≠ a • ω := fun ω => by_contra fun ne => by
    simp only [not_exists, not_and, not_not] at ne
    have f : g • ω = ω := by simpa using ne 1 N.one_mem
    obtain ⟨c, hc, not_countable_image_ball⟩ := (h _ (hb ω)).2.2
    have := one _ _ (ne _ (n.conj_mem' g coordinate_bounds_double_dim ⟨c, hc⟩)) f
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact not_countable_image_ball ((q ⟨c, hc⟩ _ _).1 (by rw [antilinear_part_eq]; exact congrArg Subtype.val (one _ _ this f)))
  obtain ⟨a, ha, u⟩ := mv ⟨_, β, m, rfl⟩
  obtain ⟨a', ha', u'⟩ := mv ⟨_, β', m', rfl⟩
  obtain ⟨i, e⟩ := exists_residue_unit_generator.exists_pow_eq u' u
  rw [← map_pow] at e
  refine ⟨a⁻¹ * g ^ i * a', N.mul_mem (N.mul_mem (N.inv_mem ha) (N.pow_mem coordinate_bounds_double_dim i)) ha', (q _ _ _).1 ?_⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff]
  exact congrArg Subtype.val e
theorem coordinate_lift_smul_1 {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {γ : T.G} (h : γ ∈ m.Γ) {x : T.X} (a : m.WittCoordinateLift V x) : m.WittCoordinateLift V (γ • x) := by
  have : ∀ f ∈ m.A V ⊤, T.ev (γ • x) f = T.ev x f := fun f b => by rw [← T.eval_smul_transform γ f x, m.mem_of_mem_function_space b γ h]
  simpa only [PadicComplexRealization.WittCoordinateLift, this _ (m.coordinate_mem_of_irreducible_chart V _), this _ (m.mem_submonoid_of_conjugate_period_lattice V _)] using a
theorem symmetric_transform_components (parabolic_conjugation_integrality : exists_adjoint_weight_projector) (div : tripotent_valuation_extension_condition) (pf : indexed_substitution_condition) : analytic_derivative_condition_23 := fun T m _ V p κ _ _ _ r _ g_of_lefschetz_and_symmetric_operators _ pow_100 _ can exists_finite_valuation_cover_2 𝓗 nb δ hδ s x sq sum_mul_map_sub_sum sl => by
  obtain ⟨reindex_sigma_of_admissible, ι, _, b, K, n, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := rel_index_bound_and_finite_cover g_of_lefschetz_and_symmetric_operators.1 nb
  obtain ⟨Φ, pb⟩ := (parabolic_conjugation_integrality T).2.2 s δ sq
  obtain ⟨Φ', pb'⟩ := (parabolic_conjugation_integrality T).2.2 s δ⁻¹ sq
  have cr : ValuationPullbackBounds m m V p s δ Φ := ⟨⟨can, g_of_lefschetz_and_symmetric_operators, g_of_lefschetz_and_symmetric_operators, exists_finite_valuation_cover_2⟩, ⟨pb, sq, sum_mul_map_sub_sum⟩, reindex_sigma_of_admissible δ hδ⟩
  have e : (K.map m.Γ.subtype).subgroupOf m.Γ = K := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective K
  have d := div T m m V p s δ Φ x cr sl (K.map m.Γ.subtype) ((T.up _ (m.inf_finite_iinf_mem_open
    (fun i => m.Γ.map (MulAut.conj (b i)).toMonoidHom) fun i => (T.up _ m.op.1).2.2 _)).1 _ fun γ h => ⟨⟨γ, h.1⟩, shifted_commutator_sandwich_eq_zero _ fun i => by
      obtain ⟨a, ha, w⟩ := Subgroup.mem_iInf.1 h.2 i
      show (b i)⁻¹ * γ * b i ∈ _
      rw [← w]; simpa [mul_assoc] using ha, rfl⟩) (e.symm ▸ n) (by rintro _ ⟨γ, h, rfl⟩ _; exact mul_106 γ h δ hδ)
  rw [Subgroup.relIndex, e] at d
  refine ⟨?_, fun N _ n nd β h β' h' => let ⟨γ, a, c⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection d _ n nd β h β' h'; ⟨γ, a, c⟩⟩
  obtain ⟨γ, -, c⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection d ⊤ inferInstance (by rw [Subgroup.index_top]; exact g_of_lefschetz_and_symmetric_operators.1.not_dvd_one) _ (nb.1 δ hδ).1 δ hδ
  refine ⟨Φ, pf T m m V p κ κ r r g_of_lefschetz_and_symmetric_operators g_of_lefschetz_and_symmetric_operators pow_100 pow_100 s δ Φ s Φ' x _ cr ⟨cr.1, ⟨pb', sq, sum_mul_map_sub_sum⟩, reindex_sigma_of_admissible _ (nb.1 δ hδ).1⟩ sl ⟨coordinate_lift_smul_1 c sl.1, ?_⟩⟩
  rw [← mul_smul δ⁻¹, show δ⁻¹ * (δ⁻¹⁻¹ * γ * δ) = γ * δ by group, mul_smul, ← T.adjoint_commutator_estimate]
  exact coordinate_lift_smul_1 γ.2 sl.2

end finite_scale_index.IntegralValuations.characters_agree_on_domain
