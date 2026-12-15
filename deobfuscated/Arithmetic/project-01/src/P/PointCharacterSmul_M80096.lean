import P.TangentMinorCrossIdentity_M66182

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1

namespace ValuedSubfieldPolynomial

theorem projective_kobayashi_chain_transfer {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' : Set (Space_1 m)} {S : Set (Space_1 M)} (hS : ∀ y ∈ S', eventually_transfer_to_alg_closed_fields ι y ∈ S) {L : ℝ}
    {p q : Space_1 m} (h : ProjectiveKobayashiChain S' L p q) :
    ProjectiveKobayashiChain S L (eventually_transfer_to_alg_closed_fields ι p) (eventually_transfer_to_alg_closed_fields ι q) := by
  induction h with
  | refl p c hc =>
    rw [transfer_smul hι]
    exact ProjectiveKobayashiChain.refl _ c hc
  | step L p X a c hX h_loc_9068 ha hc _ ih =>
    rw [transfer_smul hι]
    refine ProjectiveKobayashiChain.step L (eventually_transfer_to_alg_closed_fields ι p) (fun z => eventually_transfer_to_alg_closed_fields ι (X z)) a c ?_
      (fun z hz => hS _ (h_loc_9068 z hz)) ha hc ih
    refine differentiableOn_pi.2 fun i => ?_
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      simp only [transfer_apply_of_injective_slot hι]
      exact differentiableOn_pi.1 hX j
    · simp only [extend_eq_zero_of_not_mem_range _ hi]
      exact differentiableOn_const 0

theorem height_exceptional_set_mono_1 {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' Δ' : Set (Space_1 m)} {S Δ : Set (Space_1 M)} (hS : ∀ y ∈ S', eventually_transfer_to_alg_closed_fields ι y ∈ S)
    (hΔ : ∀ y ∈ S', eventually_transfer_to_alg_closed_fields ι y ∈ Δ → y ∈ Δ') (h : height_exceptional_set_condition S Δ) :
    height_exceptional_set_condition S' Δ' := by
  intro p hp q hq hch
  rcases h _ (hS p hp) _ (hS q hq)
      (fun ε hε => (hch ε hε).imp fun L hL => ⟨hL.1, projective_kobayashi_chain_transfer hι hS hL.2⟩) with
    ⟨c, hc⟩ | ⟨h_loc_1467, h_ne_zero_1121⟩
  · exact Or.inl ⟨c, transfer_injective hι (hc.trans (transfer_smul hι c p).symm)⟩
  · exact Or.inr ⟨hΔ p hp h_loc_1467, hΔ q hq h_ne_zero_1121⟩

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem point_character_smul {Y : ProjectiveImageCriterion k K} {y : Fin (Y.M + 1) → L} (hy : dyadic_derivation_condition.point_character_compatible Y y)
    {a : L} (ha : a ≠ 0) : dyadic_derivation_condition.point_character_compatible Y (a • y) := by
  refine ⟨smul_ne_zero ha hy.1, fun G e hG h_ne_zero_1114 => ?_⟩
  rw [SubfieldPolynomial_2.aeval_smul_of_is_homogeneous hG, hy.2 G e hG h_ne_zero_1114, mul_zero]

theorem off_boundary_smul {m s d : ℕ} {g : Fin s → MvPolynomial (Fin (m + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) {y : Fin (m + 1) → L} {O : ValuationSubring L}
    (h : OffBoundary_1 g d y O)
    {a : L} (ha : a ≠ 0) : OffBoundary_1 g d (a • y) O := by
  intro b hb log_height_rat_cast_le_1
  have hb' : y b ≠ 0 := fun h0 => hb (by simp [h0])
  obtain ⟨l, hl⟩ := h b hb' fun i => by
    have := log_height_rat_cast_le_1 i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha] using this
  refine ⟨l, ?_⟩
  rwa [SubfieldPolynomial_2.aeval_smul_of_is_homogeneous (hg l), Pi.smul_apply, smul_eq_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero d ha)]

theorem projective_coordinate_restriction {F : Type} [Field F] [Algebra k F] (V : HomogeneousPrimeIdeal F) {m s d : ℕ}
    {ι : Fin (m + 1) → Fin (V.M + 1)} (hι : Function.Injective ι)
    (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
    (g : Fin s → MvPolynomial (Fin (V.M + 1)) k) {x : Fin (V.M + 1) → F} (hx : V.DifferentialGenericPoint x)
    {O : ValuationSubring F} (h : OffBoundary_1 g d x O) :
    OffBoundary_1 (fun l => transform_polynomial_variables ι (map (algebraMap k F) (g l))) d (x ∘ ι) O := by
  intro b hb log_height_rat_cast_le_1
  obtain ⟨l, hl⟩ := h (ι b) hb fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact log_height_rat_cast_le_1 j
    · rw [generic_point_zero_off_range V hS hx hi, zero_div]
      exact zero_mem O
  refine ⟨l, ?_⟩
  rwa [aeval_reindexed_polynomial hι, extend_restrict_generic_point V hS hι hx, aeval_map_algebraMap]

end ValuedSubfieldPolynomial

open ValuedSubfieldPolynomial in
theorem auxiliary_comparison_condition_holds : auxiliary_comparison_condition_1 := by
  intro h_loc_21044 hC h_loc_5358 k _ _ _ N s d G H g hk hGH hg h_loc_16081 F _ _ _ T
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, trace_bound_of_entry_bounds, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep P = 0) ↔ P ∈ V.ideal) := by
    intro P e hP
    have h := (hQ P e hP).1
    rwa [PolynomialSubstitution_1.rename_fin_cast_self] at h
  have h_le_5864 : ∀ x ∈ Q, V.DifferentialGenericPoint x.rep := fun x hx =>
    generic_point_of_homogeneous_vanishing V x.rep_nonzero fun P e hP h_loc_4065 => (key P e hP).2 h_loc_4065 x hx
  obtain ⟨m, ι, hι, hS⟩ : ∃ (m : ℕ) (ι : Fin (m + 1) → Fin (V.M + 1)),
      Function.Injective ι ∧ ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι := by
    classical
    obtain ⟨b, hb⟩ := V.relevant
    set S := Finset.univ.filter fun i : Fin (V.M + 1) => X i ∉ V.ideal
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b, by simp [S, hb]⟩)
    refine ⟨m, S.orderEmbOfFin hm, (S.orderEmbOfFin hm).injective, fun i => ?_⟩
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_mem_389 : ∀ f ∈ G, map (algebraMap k F) f ∈ V.ideal := by
    intro f hf
    obtain ⟨e, he⟩ := hGH f (Or.inl hf)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 f hf
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, h_arg_11347⟩ := (hQP hx₀).2.1
  obtain ⟨e, he⟩ := hGH h (Or.inr hH)
  have h_loc_5717 : map (algebraMap k F) h ∉ V.ideal := fun hm => h_arg_11347 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  obtain ⟨l₀, hl₀⟩ : ∃ l, map (algebraMap k F) (g l) ∉ V.ideal := by
    obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact x₀.rep_nonzero (funext hcon)
    obtain ⟨l, hl⟩ := (hQP hx₀).2.2 ⊤ (fun c _ => ValuationSubring.mem_top c) b hb
      fun i => ValuationSubring.mem_top _
    refine ⟨l, fun hm => ?_⟩
    have h0 : aeval x₀.rep (g l) = 0 := by
      rw [← aeval_map_algebraMap F]
      exact (key _ d ((hg l).map _)).2 hm x₀ hx₀
    rw [h0, zero_div, map_zero] at hl
    simp at hl
  let Y := lifted_constraint_subspace V hS
  let g' : Fin s → MvPolynomial (Fin (m + 1)) F := fun l =>
    transform_polynomial_variables ι (map (algebraMap k F) (g l))
  let G' : MvPolynomial (Fin (m + 1)) F := transform_polynomial_variables ι (map (algebraMap k F) h)
  have hg' : ∀ l, (g' l).IsHomogeneous d := fun l => homogeneous_of_injective_rename hι ((hg l).map _)
  have h_loc_3896 : G'.IsHomogeneous e := homogeneous_of_injective_rename hι (he.map _)
  have h_loc_14425 : ∃ l, aeval Y.x (g' l) ≠ 0 :=
    ⟨l₀, fun h0 =>
      hl₀ ((aeval_lift_eq_zero_iff V hS hι ((hg l₀).map _)).1 h0)⟩
  have h_ne_zero_454 : aeval Y.x G' ≠ 0 := fun h0 =>
    h_loc_5717 ((aeval_lift_eq_zero_iff V hS hι (he.map _)).1 h0)
  have orbit_height : height_exceptional_set_condition
      {y : Space_1 (Y.M + 1) | dyadic_derivation_condition.point_character_compatible Y y ∧ ∃ l, aeval y (g' l) ≠ 0}
      {y | aeval y G' = 0} := by
    refine height_exceptional_set_mono_1 hι ?_ ?_ h_loc_16081
    · rintro y ⟨hy, l, hl⟩
      have hP := differential_generic_point_transfer V hS hι hy
      refine ⟨hP.1, fun f hf => ?_, l, ?_⟩
      · have := hP.2 _ (h_mem_389 f hf)
        rwa [aeval_map_algebraMap] at this
      · rwa [aeval_reindexed_polynomial hι, aeval_map_algebraMap] at hl
    · rintro y - hΔ
      change aeval y G' = 0
      rw [aeval_reindexed_polynomial hι, aeval_map_algebraMap]
      exact hΔ h hH
  have h_loc_5913 := h_loc_5358 F V.coordinate_field_of_two_families Y n s d e g' G' hn trace_bound_of_entry_bounds hg' h_loc_14425 h_loc_3896 h_ne_zero_454 orbit_height
  have hF : (⊤ : IntermediateField ℚ F).FG :=
    PolynomialFieldExtension.fg_top_of_finite_extension k F hk
  obtain ⟨G'', e'', h_arg_13172, h_arg_6712, hfin⟩ := h_loc_21044 F V.coordinate_field_of_two_families Y n s d g' hn hF hg' h_loc_14425 h_loc_5913
  have h_loc_13710 := hfin F T (IntermediateField.fg_top F F)
  classical
  let π : Projectivization F (Fin (V.M + 1) → F) → Projectivization F (Fin (m + 1) → F) :=
    fun x => if hx : x.rep ∘ ι = 0 then
      Projectivization.mk F (fun _ => 1) fun h1 => one_ne_zero (congrFun h1 0)
    else Projectivization.mk F (x.rep ∘ ι) hx
  have h_ne_zero_78 : {x ∈ Q | aeval (x.rep ∘ ι) G'' ≠ 0}.Finite := by
    refine Set.Finite.of_injOn (f := π) ?_ ?_ h_loc_13710
    · rintro x ⟨hx, hx0⟩
      have hxp := projective_image_of_covering_coordinates V hS hι (h_le_5864 x hx)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (x.rep ∘ ι) hxp.1
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hxp.1 := by simp [π, hxp.1]
      rw [hπ]
      change _ ∧ _ ∧ _
      rw [← ha, Units.smul_def]
      refine ⟨point_character_smul hxp a.ne_zero, ?_, fun O hO => ?_⟩
      · rw [SubfieldPolynomial_2.aeval_smul_of_is_homogeneous h_arg_13172]
        exact mul_ne_zero (pow_ne_zero _ a.ne_zero) hx0
      · exact off_boundary_smul hg'
          (projective_coordinate_restriction V hι hS g (h_le_5864 x hx) ((hQP hx).2.2 O hO)) a.ne_zero
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ hxx
      have hp := projective_image_of_covering_coordinates V hS hι (h_le_5864 x hx)
      have hp' := projective_image_of_covering_coordinates V hS hι (h_le_5864 x' hx')
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hp.1 := by simp [π, hp.1]
      have hπ' : π x' = Projectivization.mk F (x'.rep ∘ ι) hp'.1 := by simp [π, hp'.1]
      rw [hπ, hπ'] at hxx
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ hp.1 hp'.1).1 hxx
      rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x']
      refine (Projectivization.mk_eq_mk_iff F _ _ x.rep_nonzero x'.rep_nonzero).2 ⟨a, ?_⟩
      calc a • x'.rep = a • eventually_transfer_to_alg_closed_fields ι (x'.rep ∘ ι) := by
            rw [extend_restrict_generic_point V hS hι (h_le_5864 x' hx')]
        _ = eventually_transfer_to_alg_closed_fields ι (a • (x'.rep ∘ ι)) := by
            rw [Units.smul_def, Units.smul_def, transfer_smul hι]
        _ = eventually_transfer_to_alg_closed_fields ι (x.rep ∘ ι) := by rw [ha]
        _ = x.rep := extend_restrict_generic_point V hS hι (h_le_5864 x hx)
  have h_mem_1048 : {x ∈ Q | aeval x.rep (rename ι G'') = 0}.Infinite := by
    intro hfz
    refine (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2 ((hfz.union h_ne_zero_78).subset fun x hx => ?_)
    by_cases h0 : aeval (x.rep ∘ ι) G'' = 0
    · exact Or.inl ⟨hx, by rwa [aeval_rename]⟩
    · exact Or.inr ⟨hx, h0⟩
  have szp_100 := (hQ (rename ι G'') e'' h_arg_13172.rename_isHomogeneous).2.1 h_mem_1048
  have h_loc_25116 := (key _ e'' h_arg_13172.rename_isHomogeneous).1 szp_100
  exact h_arg_6712 ((projective_image_homogeneous_test V hS hι h_arg_13172).2 h_loc_25116)

end w_arith.Hyperbolic_1.Log_1
