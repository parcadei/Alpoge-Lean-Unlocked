module
public import P.OneMatrixAction_M60378
public import P.WittLiftSubtractionCompatibility_M59692

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.intermediate_polynomial_reduction
open MvPolynomial

theorem exists_finite_nsmul_preimage_cover {A : Type} [AddCommGroup A] {H H₀ : AddSubgroup A} (h₀ : H₀ ≤ H)
    (hfi : (H₀.addSubgroupOf H).FiniteIndex) (height_ratio_le : add_subgroup_condition H₀) {N : ℕ} (hN : N ≠ 0)
    (hfin : {x : A | N • x = 0}.Finite) : ∃ U : Set A, U.Finite ∧ ∀ x, N • x ∈ H → ∃ u ∈ U, x - u ∈ H := by
  classical
  haveI : Finite (H ⧸ H₀.addSubgroupOf H) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨⋃ r ∈ Set.range fun q : H ⧸ H₀.addSubgroupOf H => ((q.out : H) : A), {x | N • x = r}, ?_, ?_⟩
  · refine (Set.finite_range _).biUnion fun r _ => ?_
    by_cases hr : ∃ x₀, N • x₀ = r
    · obtain ⟨x₀, rfl⟩ := hr
      refine (hfin.image (x₀ + ·)).subset fun x hx => ⟨x - x₀, ?_, by abel⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [smul_sub, hx, sub_self]
    · exact Set.finite_empty.subset fun x hx => hr ⟨x, hx⟩
  · intro x hx
    have hq : -((QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H).out) + ⟨N • x, hx⟩ ∈
        H₀.addSubgroupOf H := (QuotientAddGroup.eq).1 (QuotientAddGroup.out_eq' _)
    rw [AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨h', hh', hN'⟩ := height_ratio_le N hN _ hq
    refine ⟨x - h', Set.mem_biUnion
      (Set.mem_range_self (QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H)) ?_, by simpa using h₀ hh'⟩
    simp only [Set.mem_setOf_eq]
    rw [smul_sub, hN']
    push_cast
    abel

theorem valuation_prime_and_j_constant_eq_one {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (h_loc_4461 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  have hle : ∀ n : ℤ, O.valuation (n : E) ≤ 1 := fun n => (O.valuation_le_one_iff _).2 (intCast_mem O n)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O m)) (not_lt.1 fun hlt => ?_)
  have h1 : ((p : ℤ) * Nat.gcdA p m + m * Nat.gcdB p m : ℤ) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, (hp.coprime_iff_not_dvd.2 hm).gcd_eq_one, Nat.cast_one]
  have h2 : ((p : E) * (Nat.gcdA p m : E) + (m : E) * (Nat.gcdB p m : E)) = 1 := by
    have := congrArg (Int.cast : ℤ → E) h1
    push_cast at this
    exact this
  have : O.valuation (1 : E) < 1 := by
    rw [← h2]
    apply Valuation.map_add_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) h_loc_4461
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at this

theorem prime_power_difference_mem {A : Type} [AddCommGroup A] (hB : valuation_product_condition) (H : AddSubgroup A)
    (τ : Module.End ℤ A) (hτ : ∀ b ∈ H, τ b ∈ H) {p : ℕ} (hp : p.Prime) (h2 : ∀ x, p ^ 2 • x ∈ H → τ x - x ∈ H)
    {t : A} {e : ℕ} (he : p ^ e • (τ t - t) ∈ H) (ht : τ t - t ∉ H) :
    ∃ j : ℕ, (τ ^ j) t - t ∉ H ∧ p • ((τ ^ j) t - t) ∈ H := by
  let τ' : Module.End ℤ (A ⧸ H) := (QuotientAddGroup.map H H τ.toAddMonoidHom fun b hb => hτ b hb).toIntLinearMap
  have uniform_intermediate_valuation_condition_1 : ∀ x, τ' (QuotientAddGroup.mk x) = QuotientAddGroup.mk (τ x) := fun x => rfl
  have ten_101 : ∀ j x, (τ' ^ j) (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((τ ^ j) x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ, Module.End.mul_apply, uniform_intermediate_valuation_condition_1, ih, pow_succ, Module.End.mul_apply]
  have hmem : ∀ x y : A, (QuotientAddGroup.mk x : A ⧸ H) = QuotientAddGroup.mk y ↔ x - y ∈ H :=
    fun x y => QuotientAddGroup.eq_iff_sub_mem
  have house_zero_2 : ∀ (n : ℕ) (x : A), n • ((QuotientAddGroup.mk x : A ⧸ H)) = 0 ↔ n • x ∈ H := fun n x => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hfix : ∀ w : A ⧸ H, p ^ 2 • w = 0 → τ' w = w := by
    intro w hw
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [uniform_intermediate_valuation_condition_1, hmem]
    exact h2 x ((house_zero_2 _ x).1 hw)
  have eva_108 : τ' (QuotientAddGroup.mk t) ≠ QuotientAddGroup.mk t := by
    rw [uniform_intermediate_valuation_condition_1]; exact fun h => ht ((hmem _ _).1 h)
  have h_loc_11950 : p ^ e • (τ' (QuotientAddGroup.mk t) - QuotientAddGroup.mk t) = 0 := by
    rw [uniform_intermediate_valuation_condition_1, ← QuotientAddGroup.mk_sub, house_zero_2]; exact he
  obtain ⟨j, hj1, hj2⟩ := hB (A ⧸ H) τ' p hp hfix _ e eva_108 h_loc_11950
  rw [ten_101, ← QuotientAddGroup.mk_sub, house_zero_2] at hj2
  exact ⟨j, fun h => hj1 (by rw [ten_101]; exact (hmem _ _).2 h), hj2⟩

variable (S : SmoothHomogeneousPresentation)

theorem exists_normalized_integral_coordinates (O : ValuationSubring S.E) (a : S.G.FieldValuedPoint S.E) :
    S.Integral O a ↔ ∃ x, a.BaseChangeCompatibility x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, h_loc_13692, o, ho, wed_100⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at wed_100
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, wed_100, div_one]
    exact (O.valuation_le_one_iff _).2 (h_loc_13692 l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem valuation_unit_map {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : ramification_condition O q τ)
    {a : S.E} (ha : a ∈ O) (wed_100 : O.valuation a = 1) : O.valuation (τ a) = 1 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at wed_100
  have hinv : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, wed_100, inv_one])
  have h1 : τ a ∈ O := (hτ.1 a).1 ha
  have h2 : (τ a)⁻¹ ∈ O := by rw [← map_inv₀]; exact (hτ.1 _).1 hinv
  have eva_108 : τ a ≠ 0 := (map_ne_zero τ).2 ha0
  exact (O.valuation_eq_one_iff ⟨τ a, h1⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨(τ a)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ eva_108)⟩)

theorem integral_arithmetic_action {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : ramification_condition O q τ)
    {a : S.G.FieldValuedPoint S.E} (h : S.Integral O a) : S.Integral O (S.arithmeticAction_1 τ a) := by
  obtain ⟨x, hx, h_loc_13692, o, ho, wed_100⟩ := h
  exact ⟨fun l => τ (x l), S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, fun l => (hτ.1 _).1 (h_loc_13692 l), o, ho,
    valuation_unit_map S hτ (h_loc_13692 o) wed_100⟩

theorem arithmetic_action_congruent {O : ValuationSubring S.E} {τ : S.E ≃ₐ[S.k] S.E} (hτ : ramification_condition O 1 τ)
    {a : S.G.FieldValuedPoint S.E} (h : S.Integral O a) : S.congruent_mod_valuation O (S.arithmeticAction_1 τ a) a := by
  obtain ⟨x, hx, h_loc_13692, o, ho, wed_100⟩ := h
  exact ⟨fun l => τ (x l), x, S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, hx,
    ⟨fun l => (hτ.1 _).1 (h_loc_13692 l), o, ho, valuation_unit_map S hτ (h_loc_13692 o) wed_100⟩,
    fun l => by simpa using hτ.2 _ (h_loc_13692 l)⟩

theorem torsion_reduction_criterion {O : ValuationSubring S.E} {p : ℕ} (hp : p.Prime) (h_loc_4461 : O.valuation (p : S.E) < 1)
    (hL : ∀ (u : S.G.FieldValuedPoint S.E) (m : ℕ), S.congruent_mod_valuation O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0)
    {H₁ : AddSubgroup (S.G.FieldValuedPoint S.E)} (hH₁ : ∀ u, u ∈ H₁ ↔ S.congruent_mod_valuation O u 0) {u : S.G.FieldValuedPoint S.E} (hu : u ∈ H₁)
    {n : ℕ} (hn : n ≠ 0) (h_loc_6260 : n • u = 0) : ∃ e : ℕ, p ^ e • u = 0 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, hL _ m ((hH₁ _).1 (H₁.nsmul_mem hu _)) (valuation_prime_and_j_constant_eq_one O hp h_loc_4461 hm) ?_⟩
  rw [← mul_nsmul', mul_comm m]
  exact h_loc_6260

theorem arithmetic_action_eq_of_fixing (F : IntermediateField S.k S.E) {γ : S.G.FieldValuedPoint S.E}
    (hF : ∀ x b, γ.BaseChangeCompatibility x → x b = 1 → ∀ l, x l ∈ F) {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ F.fixingSubgroup) :
    S.arithmeticAction_1 τ γ = γ := by
  obtain ⟨o, -, ho⟩ := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep γ).interior_of_base_change
  have hx := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep γ).smul (inv_ne_zero ho)
  have hxo : ((γ.1.rep o)⁻¹ • γ.1.rep) o = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ho]
  have h1 := S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  have heq : (fun l => (τ : S.E →ₐ[S.k] S.E) (((γ.1.rep o)⁻¹ • γ.1.rep) l)) = (γ.1.rep o)⁻¹ • γ.1.rep := by
    ext l
    have := (mem_fixingSubgroup_iff _).1 hτ _ (hF _ o hx hxo l)
    rw [AlgEquiv.smul_def] at this
    simpa using this
  rw [heq] at h1
  exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext h1 hx

theorem arithmetic_action_preserves_witt_polynomials {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.FieldValuedPoint K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.binary_witt_polynomials P ↔ S.arithmeticAction_1 τ p ∈ S.binary_witt_polynomials P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.FieldValuedPoint S.E} (hb : b ∈ S.point_subgroup P) :
    S.arithmeticAction_1 τ b ∈ S.point_subgroup P := by
  rw [S.mem_point_subgroup_iff] at hb ⊢
  intro p hp
  have h1 : S.arithmeticAction_1 τ (S.arithmeticAction_1 τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.matrix_mul_action_eq_comp_apply, mul_inv_cancel, S.one_matrix_action, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end intermediate_polynomial_reduction

theorem intermediate_polynomial_reduction_holds_1 : intermediate_polynomial_reduction := by
  intro h_mem_1883 hCE hSC derivation_mem_2 hFG hGE h_loc_22470 h_le_2234 h_ne_zero_828 hne_107 h_le_6544 h_loc_11661
  intro S K _ _ _ _ P h_arg_7972 hgen Γ₀ h_arg_8977 h_loc_17519 F₀ hF₀
  classical
  obtain ⟨hclosed, h_arg_5738⟩ := hSC S K P hgen
  obtain ⟨S₀, h_arg_13370, h_arg_11552, h_arg_4574, -⟩ := hCE S (S.point_subgroup P) hclosed
  obtain ⟨F₁, hF₁, h_arg_14447, -⟩ := derivation_mem_2 S K P
  obtain ⟨F₂, T₂, hF₂, h_loc_35⟩ := h_le_6544 S K P hgen
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨h_le_4594, h_exists_135⟩ := h_arg_7972
  obtain ⟨g, hg⟩ := h_arg_8977
  have hex : ∀ γ : S.G.FieldValuedPoint S.E, ∃ o, S.ω.Λ o = ∅ ∧ γ.1.rep o ≠ 0 :=
    fun γ => (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep γ).interior_of_base_change
  choose mem_of_compatible_ring_lift h_ne_zero_940 using hex
  obtain ⟨p, O, hp, h_loc_4461, h_loc_9731, h_lt_494⟩ := h_ne_zero_828 S.k S.E (T₂ ∪ T₃ ∪ h_le_4594.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (mem_of_compatible_ring_lift γ))
  have hT₂ : ∀ t ∈ T₂, t ∈ O := fun t ht =>
    h_loc_9731 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
  have h_mem_1846 : ∀ t ∈ T₃, t ∈ O := fun t ht =>
    h_loc_9731 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
  have hT₄ : ∀ t ∈ h_le_4594, algebraMap S.k S.E t ∈ O := fun t ht =>
    h_loc_9731 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  have h_mem_315 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (mem_of_compatible_ring_lift γ) ∈ O := fun γ hγ l =>
    h_loc_9731 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
  have hlo_168 : S.iterated_derivative_bound O := hT₃ O h_mem_1846
  obtain ⟨H, H₁, hH, hH₁, h_arg_1375⟩ := h_loc_22470 S O hlo_168
  have h_loc_13245 : ∀ a : S.G.FieldValuedPoint S.E, (∃ n : ℕ, n ≠ 0 ∧ n • a ∈ Γ₀) → S.Integral O a := by
    have h_mem_668 : ∀ γ ∈ (g : Set (S.G.FieldValuedPoint S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((intermediate_polynomial_reduction.exists_normalized_integral_coordinates S O γ).2
        ⟨_, HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep γ, mem_of_compatible_ring_lift γ, (h_ne_zero_940 γ).1, (h_ne_zero_940 γ).2, h_mem_315 γ hγ⟩)
    have h_loc_16471 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 h_mem_668
    rintro a ⟨n, hn, hna⟩
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (intermediate_polynomial_reduction.exists_normalized_integral_coordinates S O _).1 ((hH _).1 (h_loc_16471 hna))
    exact (intermediate_polynomial_reduction.exists_normalized_integral_coordinates S O a).2 ⟨_, HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a,
      h_exists_135 S.E O hT₄ n a _ y hn (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a) hy ⟨o, ho, hyo, hyr⟩⟩
  have h_loc_13670 : ∀ u : S.G.FieldValuedPoint S.E, IsOfFinAddOrder u → S.Integral O u := fun u hu =>
    h_loc_13245 u ⟨addOrderOf u, hu.addOrderOf_pos.ne', by rw [addOrderOf_nsmul_eq_zero]; exact Γ₀.zero_mem⟩
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain ⟨U₀, h_arg_3120, hU₀⟩ := intermediate_polynomial_reduction.exists_finite_nsmul_preimage_cover h_arg_13370 h_arg_11552 h_arg_4574 hp2 (h_mem_1883 S _ hp2)
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₃, h_loc_4493, h_arg_3049⟩ := hFG S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.E
    (AddSubgroup.closure ((g : Set (S.G.FieldValuedPoint S.E)) ∪ U₀))
    ⟨g ∪ h_arg_3120.toFinset, by rw [Finset.coe_union, Set.Finite.coe_toFinset]⟩
  haveI := hF₀; haveI := hF₁; haveI := hF₂; haveI := h_loc_4493
  let F : IntermediateField S.k S.E := F₀ ⊔ F₁ ⊔ F₂ ⊔ F₃
  have h_finite_18 : FiniteDimensional S.k F := inferInstance
  have h_loc_4578 : F₀ ≤ F := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have h_loc_20612 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have h_loc_16716 : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans le_sup_left)
  have h_le_2282 : F.fixingSubgroup ≤ F₃.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_right
  have h_mem_908 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ AddSubgroup.closure ((g : Set (S.G.FieldValuedPoint S.E)) ∪ U₀),
      S.arithmeticAction_1 τ γ = γ := fun τ hτ γ hγ => intermediate_polynomial_reduction.arithmetic_action_eq_of_fixing S F₃ (h_arg_3049 γ hγ) (h_le_2282 hτ)
  have h_mem_2558 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ Γ₀, S.arithmeticAction_1 τ γ = γ := fun τ hτ γ hγ =>
    h_mem_908 τ hτ γ (by rw [← hg] at hγ; exact AddSubgroup.closure_mono Set.subset_union_left hγ)
  have h_mem_187 : ∀ τ ∈ F.fixingSubgroup, ∀ u ∈ U₀, S.arithmeticAction_1 τ u = u := fun τ hτ u hu =>
    h_mem_908 τ hτ u (AddSubgroup.subset_closure (Set.subset_union_right hu))
  have hloc : ∀ τ ∈ F.fixingSubgroup, ∀ q, q ∈ S.binary_witt_polynomials P ↔ S.arithmeticAction_1 τ q ∈ S.binary_witt_polynomials P :=
    fun τ hτ => h_arg_14447 τ (h_loc_20612 hτ)
  have hstab : ∀ τ ∈ F.fixingSubgroup, ∀ b ∈ S.point_subgroup P, S.arithmeticAction_1 τ b ∈ S.point_subgroup P :=
    fun τ hτ b hb => intermediate_polynomial_reduction.arithmetic_action_preserves_witt_polynomials S P F.fixingSubgroup hloc hτ hb
  have h2 : ∀ τ ∈ F.fixingSubgroup, ∀ x, p ^ 2 • x ∈ S.point_subgroup P → S.arithmeticAction_1 τ x - x ∈ S.point_subgroup P := by
    intro τ hτ x hx
    obtain ⟨u, hu, hxu⟩ := hU₀ x hx
    have e : S.arithmeticAction_1 τ x - x = S.arithmeticAction_1 τ (x - u) - (x - u) := by rw [map_sub, h_mem_187 τ hτ u hu]; abel
    rw [e]
    exact sub_mem (hstab τ hτ _ hxu) hxu
  let U : Finset (S.G.FieldValuedPoint S.E) := h_arg_3120.toFinset.filter (· ∉ S.point_subgroup P)
  let A : Set (S.G.FieldValuedPoint S.E) :=
    {t ∈ {q ∈ S.binary_witt_polynomials P | ∃ n : ℕ, n ≠ 0 ∧ n • q ∈ Γ₀} | ∀ u ∈ U, t + u ∉ S.binary_witt_polynomials P}
  have hA : S.point_set_relation P A := h_arg_5738 _ U ⟨fun q hq => hq.1, h_loc_17519⟩ fun u hu => (Finset.mem_filter.1 hu).2
  have hAst : ∀ τ ∈ F.fixingSubgroup, ∀ t ∈ A, S.arithmeticAction_1 τ t ∈ A := by
    rintro τ hτ t ⟨⟨core_of_structural_hypotheses, n, hn, hnt⟩, htu⟩
    refine ⟨⟨(hloc τ hτ t).1 core_of_structural_hypotheses, n, hn, ?_⟩, fun u hu h => htu u hu ?_⟩
    · rw [← map_nsmul, h_mem_2558 τ hτ _ hnt]; exact hnt
    · rw [hloc τ hτ, map_add, h_mem_187 τ hτ u (h_arg_3120.mem_toFinset.1 (Finset.mem_filter.1 hu).1)]; exact h
  have h_loc_21255 : ∀ τ ∈ F.fixingSubgroup, ∀ j : ℕ, ∀ t ∈ A, (S.arithmeticAction_1 τ ^ j) t ∈ A := by
    intro τ hτ j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hAst τ hτ t ht)
  obtain ⟨-, hL⟩ := h_le_2234 S O hlo_168
  have combine_arithmetic_bounds : ∀ τ ∈ F.fixingSubgroup, ramification_condition O 1 τ → ∀ t ∈ A, S.arithmeticAction_1 τ t - t ∈ S.point_subgroup P := by
    intro τ hτ h_loc_25075 t ht
    have hti := h_loc_13245 t ht.1.2
    have hd : S.arithmeticAction_1 τ t - t ∈ H₁ :=
      (h_arg_1375 _ ((hH _).2 (intermediate_polynomial_reduction.integral_arithmetic_action S h_loc_25075 hti)) t ((hH _).2 hti)).2
        (intermediate_polynomial_reduction.arithmetic_action_congruent S h_loc_25075 hti)
    obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hnd : n • (S.arithmeticAction_1 τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, h_mem_2558 τ hτ _ hnt, sub_self]
    obtain ⟨e, he⟩ := intermediate_polynomial_reduction.torsion_reduction_criterion S hp h_loc_4461 hL hH₁ hd hn hnd
    by_contra hns
    obtain ⟨j, hj1, hj2⟩ := intermediate_polynomial_reduction.prime_power_difference_mem h_loc_11661 (S.point_subgroup P) (S.arithmeticAction_1 τ)
      (hstab τ hτ) hp (h2 τ hτ) (by rw [he]; exact zero_mem _) hns
    obtain ⟨u, hu, hdu⟩ := hU₀ _ (by rw [pow_two, mul_nsmul']; exact (S.point_subgroup P).nsmul_mem hj2 p)
    have hus : u ∉ S.point_subgroup P := fun h => hj1 (by simpa using add_mem hdu h)
    have hmem := (S.mem_point_subgroup_iff P _).1 (neg_mem hdu) _ (h_loc_21255 τ hτ j t ht).1.1
    apply ht.2 u (Finset.mem_filter.2 ⟨h_arg_3120.mem_toFinset.2 hu, hus⟩)
    convert hmem using 1
    abel
  obtain ⟨⟨σ, h_loc_48, q, hq, hσ⟩, h_loc_20058⟩ := h_lt_494 F h_finite_18
  obtain ⟨Φ₀, h_mem_2415, h_loc_11178⟩ := hne_107 S O hlo_168 h_loc_13670 q σ hq hσ
  obtain ⟨c, hc, hc'⟩ := h_loc_35 O hlo_168 hT₂ p hp h_loc_4461 {τ | τ ∈ F.fixingSubgroup ∧ ramification_condition O 1 τ}
    (fun τ hτ => ⟨h_loc_16716 hτ.1, hτ.2⟩) h_loc_20058
  refine ⟨F, A, c • Φ₀, h_loc_4578, h_finite_18, hA, fun t ht => ht.1.2, ?_, σ, h_loc_48, fun τ hτ =>
    ⟨h_mem_2558 τ hτ, fun t ht => ⟨hAst τ hτ t ht, ?_⟩⟩⟩
  · intro j hj
    obtain ⟨a, b, R, hR, hab⟩ := h_mem_2415 j hj
    refine ⟨a, (c : Polynomial ℤ) * b, c * R, mul_ne_zero (by exact_mod_cast hc) hR, ?_⟩
    rw [nsmul_eq_mul, map_mul, ← hab, map_natCast]
    ring
  · obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hy : n • (S.arithmeticAction_1 τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, h_mem_2558 τ hτ _ hnt, sub_self]
    have field_condition_of_dehomogenization_1 : IsOfFinAddOrder (S.arithmeticAction_1 τ t - t) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hy⟩
    rw [map_nsmul, LinearMap.smul_apply]
    refine hc' _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_nsmul, hy, map_zero]⟩)
      (h_loc_11178 _ field_condition_of_dehomogenization_1) ?_
    rintro τ' ⟨h_arg_11856, h_arg_2311⟩
    let M : AddSubgroup (S.G.FieldValuedPoint S.E) :=
      (S.point_subgroup P).comap (S.arithmeticAction_1 τ' - 1 : Module.End ℤ (S.G.FieldValuedPoint S.E)).toAddMonoidHom
    have h_iff_18 : ∀ z, z ∈ M ↔ S.arithmeticAction_1 τ' z - z ∈ S.point_subgroup P := fun z => Iff.rfl
    have h_loc_24416 : ∀ i : ℕ, ((S.arithmeticAction_1 σ) ^ i) (S.arithmeticAction_1 τ t - t) ∈ M := by
      intro i
      rw [h_iff_18, map_sub]
      have ha := h_loc_21255 σ h_loc_48 i _ (hAst τ hτ t ht)
      have hb := h_loc_21255 σ h_loc_48 i t ht
      rw [map_sub, show ∀ a b : S.G.FieldValuedPoint S.E, S.arithmeticAction_1 τ' a - S.arithmeticAction_1 τ' b - (a - b) = (S.arithmeticAction_1 τ' a - a) - (S.arithmeticAction_1 τ' b - b)
        from fun a b => by abel]
      exact sub_mem (combine_arithmetic_bounds τ' h_arg_11856 h_arg_2311 _ ha) (combine_arithmetic_bounds τ' h_arg_11856 h_arg_2311 _ hb)
    have wed_100 : Polynomial.aeval (S.arithmeticAction_1 σ) Φ₀ (S.arithmeticAction_1 τ t - t) ∈ M := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (h_loc_24416 i) _
    exact (h_iff_18 _).1 wed_100

end Corollaries_1.LogCotangent_1
