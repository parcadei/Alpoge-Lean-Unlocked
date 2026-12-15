import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem exists_finite_dimensional_supplement {V : Type} [AddCommGroup V] [Module k V]
    (A B X : Submodule k V) (h_le_5470 : A ≤ X) (hQ : FiniteDimensional k (V ⧸ (A ⊔ B)))
    (hXB : FiniteDimensional k ↥(X ⊓ B)) :
    ∃ W : Submodule k V, FiniteDimensional k W ∧ X ≤ A ⊔ W := by
  set p : Submodule k X := Submodule.comap X.subtype (A ⊔ B) with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  have exists_det_difference_representation : LinearMap.ker ((A ⊔ B).mkQ ∘ₗ X.subtype) = p := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hfin : FiniteDimensional k (X ⧸ p) := by
    rw [← exists_det_difference_representation]
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  have h_finite_35 : FiniteDimensional k q := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl p q hq)
  refine ⟨q.map X.subtype ⊔ (X ⊓ B), inferInstance, ?_⟩
  intro x hx
  have htop : (⟨x, hx⟩ : X) ∈ p ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  have h_loc_20036 : (y : V) ∈ (A ⊔ B) ⊓ X := ⟨hy, y.2⟩
  rw [sup_inf_assoc_of_le B h_le_5470] at h_loc_20036
  have hx' : x = (y : V) + (z : V) := by rw [← Submodule.coe_add, hyz]
  rw [hx']
  refine Submodule.add_mem _ ?_ ?_
  · refine (sup_le_sup_left ?_ A) h_loc_20036
    exact le_trans (by rw [inf_comm]) le_sup_right
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨z, hz, rfl⟩)

private theorem place_operator_pow_apply (C : ↥(place_function_submodule k F) →ₗ[k] ↥(place_function_submodule k F))
    (c : Place_1 k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : Place_1 k F → F) P = c P ((v : Place_1 k F → F) P)) (j : ℕ)
    (v : ↥(place_function_submodule k F)) (P : Place_1 k F) :
    ((C ^ j) v : Place_1 k F → F) P = (c P ^ j) ((v : Place_1 k F → F) P) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, hC, pow_succ, Module.End.mul_apply]

private theorem single_mem_place_function_submodule (P : Place_1 k F) (w : F) :
    (Pi.single P w : Place_1 k F → F) ∈ place_function_submodule k F := by
  apply Submodule.subset_span
  refine (Set.finite_singleton P).subset fun Q hQ => ?_
  by_contra eva_108
  exact hQ (by rw [Pi.single_eq_of_ne eva_108]; exact Or.inl rfl)

private theorem place_operator_finite_support (hT : valuation_compatibility_3) (C : ↥(place_function_submodule k F) →ₗ[k] ↥(place_function_submodule k F))
    (c : Place_1 k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : Place_1 k F → F) P = c P ((v : Place_1 k F → F) P))
    (S : Finset (Place_1 k F)) (hS : ∀ P ∉ S, c P * c P = 0) (hP : ∀ P ∈ S, endomorphism_condition_1 (c P)) :
    endomorphism_condition_1 C ∧ endomorphism_scalar C = ∑ P ∈ S, endomorphism_scalar (c P) := by
  choose n hn using hP
  let m : Place_1 k F → ℕ := fun P => if h : P ∈ S then n P h else 0
  let CompatibleLieCongruences : Place_1 k F → Submodule k F :=
    fun P => if P ∈ S then LinearMap.range (c P ^ m P) else ⊥
  have h_loc_8925 : ∀ P (h : P ∈ S), m P = n P h := fun P h => by simp [m, h]
  have h_mem_1592 : ∀ P ∈ S, CompatibleLieCongruences P = LinearMap.range (c P ^ m P) := fun P h => by simp [CompatibleLieCongruences, h]
  have h_loc_24683 : ∀ P ∉ S, CompatibleLieCongruences P = ⊥ := fun P h => by simp [CompatibleLieCongruences, h]
  have h_mem_689 : ∀ P ∈ S, FiniteDimensional k ↥(CompatibleLieCongruences P) := fun P h => by
    rw [h_mem_1592 P h, h_loc_8925 P h]; exact hn P h
  have h_mem_1599 : ∀ P, ∀ w ∈ CompatibleLieCongruences P, c P w ∈ CompatibleLieCongruences P := by
    intro P w hw
    by_cases h : P ∈ S
    · rw [h_mem_1592 P h] at hw ⊢
      obtain ⟨u, rfl⟩ := hw
      refine ⟨c P u, ?_⟩
      have := congrArg (fun φ : F →ₗ[k] F => φ u) ((Commute.refl (c P)).pow_left (m P)).eq
      simpa using this
    · rw [h_loc_24683 P h, Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
  let W : Submodule k ↥(place_function_submodule k F) := (Submodule.pi Set.univ CompatibleLieCongruences).comap (place_function_submodule k F).subtype
  have h_iff_27 : ∀ v, v ∈ W ↔ ∀ P, (v : Place_1 k F → F) P ∈ CompatibleLieCongruences P := by
    intro v; simp [W, Submodule.mem_pi]
  have hinv : ∀ v ∈ W, C v ∈ W := by
    intro v wed_100
    rw [h_iff_27] at wed_100 ⊢
    intro P
    rw [hC]
    exact h_mem_1599 P _ (wed_100 P)
  have ten_101 : ∀ v, (C ^ ((∑ P ∈ S, m P) + 2)) v ∈ W := by
    intro v
    rw [h_iff_27]
    intro P
    rw [place_operator_pow_apply C c hC]
    by_cases h : P ∈ S
    · rw [h_mem_1592 P h]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        ((Finset.single_le_sum (fun Q _ => Nat.zero_le (m Q)) h).trans (Nat.le_add_right _ 2))
      rw [hd, pow_add, Module.End.mul_apply]
      exact LinearMap.mem_range_self _ _
    · rw [h_loc_24683 P h, Submodule.mem_bot, pow_add, pow_two, hS P h, mul_zero, LinearMap.zero_apply]
  let pr : ∀ P, ↥W →ₗ[k] ↥(CompatibleLieCongruences P) := fun P => LinearMap.codRestrict (CompatibleLieCongruences P)
    ((LinearMap.proj P).comp ((place_function_submodule k F).subtype.comp W.subtype)) (fun v => (h_iff_27 v.1).1 v.2 P)
  have h_loc_256 : ∀ P (w : ↥(CompatibleLieCongruences P)), (⟨Pi.single P (w : F), single_mem_place_function_submodule P w⟩ : ↥(place_function_submodule k F)) ∈ W := by
    intro P w
    rw [h_iff_27]
    intro Q
    by_cases hQ : Q = P
    · subst hQ; simp
    · simp only [Pi.single_eq_of_ne hQ]; exact (CompatibleLieCongruences Q).zero_mem
  let ι : ∀ P, ↥(CompatibleLieCongruences P) →ₗ[k] ↥W := fun P => LinearMap.codRestrict W
    (LinearMap.codRestrict (place_function_submodule k F) ((LinearMap.single k (fun _ : Place_1 k F => F) P).comp
      (CompatibleLieCongruences P).subtype) (fun w => single_mem_place_function_submodule P w)) (fun w => h_loc_256 P w)
  have h_loc_3157 : ∀ P (w : ↥(CompatibleLieCongruences P)), (((ι P w : ↥(place_function_submodule k F))) : Place_1 k F → F) = Pi.single P (w : F) :=
    fun P w => rfl
  have h_loc_18779 : ∀ P (v : ↥W), ((pr P v : F)) = ((v : ↥(place_function_submodule k F)) : Place_1 k F → F) P :=
    fun P v => rfl
  have hsum : ∀ v : ↥W, ∑ P ∈ S, ι P (pr P v) = v := by
    intro v
    apply Subtype.ext; apply Subtype.ext; funext Q
    simp only [Submodule.coe_sum, Finset.sum_apply, h_loc_3157, h_loc_18779]
    rw [Finset.sum_pi_single]
    split_ifs with hQ
    · rfl
    · have := (h_iff_27 v.1).1 v.2 Q
      rw [h_loc_24683 Q hQ, Submodule.mem_bot] at this
      exact this.symm
  have : ∀ P : ↥S, FiniteDimensional k ↥(CompatibleLieCongruences (P : Place_1 k F)) := fun P => h_mem_689 P.1 P.2
  have h_finite_26 : FiniteDimensional k ↥W := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun P : ↥S => pr P.1) ?_
    intro v w hvw
    rw [← hsum v, ← hsum w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have := congrFun hvw ⟨P, hP⟩
    simp only [LinearMap.pi_apply] at this
    rw [this]
  obtain ⟨hfin, trace_bound_of_entry_bounds⟩ := hT k _ C W _ hinv h_finite_26 ten_101
  refine ⟨hfin, trace_bound_of_entry_bounds.trans ?_⟩
  have hsplit : C.restrict hinv = ∑ P ∈ S, (C.restrict hinv ∘ₗ ι P) ∘ₗ pr P := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← hsum v]
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have := h_mem_689 P hP
  rw [LinearMap.trace_comp_comm']
  have h_mem_2049 : ∀ w, (c P ^ m P) w ∈ CompatibleLieCongruences P := by
    intro w; rw [h_mem_1592 P hP]; exact LinearMap.mem_range_self _ _
  rw [(hT k F (c P) (CompatibleLieCongruences P) (m P) (h_mem_1599 P) (h_mem_689 P hP) h_mem_2049).2]
  congr 1
  refine LinearMap.ext fun w => Subtype.ext ?_
  change ((C ((ι P w : ↥(place_function_submodule k F)))) : Place_1 k F → F) P = c P w
  rw [hC, h_loc_3157, Pi.single_eq_same]

private def place_submodule (P : Place_1 k F) : Submodule k F where
  carrier := P.R
  add_mem' := P.R.add_mem _ _
  zero_mem' := P.R.zero_mem
  smul_mem' c a ha := by
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.coefficient_map_eq c) ha

private noncomputable def place_linear_map (P : Place_1 k F) : F →ₗ[k] F :=
  (place_submodule P).subtype ∘ₗ
    Submodule.projectionOnto _ _ (Submodule.exists_isCompl (place_submodule P)).choose_spec

private theorem local_part_mem (P : Place_1 k F) (v : F) : place_linear_map P v ∈ P.R := by
  simp only [place_linear_map]
  exact (Submodule.projectionOnto _ _ (Submodule.exists_isCompl (place_submodule P)).choose_spec v).2

private theorem place_projection_of_mem (P : Place_1 k F) {v : F} (wed_100 : v ∈ P.R) : place_linear_map P v = v := by
  have := Submodule.projectionOnto_apply_left
    (Submodule.exists_isCompl (place_submodule P)).choose_spec
    ⟨v, show v ∈ place_submodule P from wed_100⟩
  simpa [place_linear_map] using congrArg Subtype.val this

private theorem mem_place_submodule_of_finite_exceptions {α : Place_1 k F → F}
    (h : {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 (α P)}.Finite) : α ∈ place_function_submodule k F :=
  Submodule.subset_span h

private theorem mem_diagonal_iff_1 {α : Place_1 k F → F} : α ∈ exists_rational_shift_diagonal k F ↔ ∃ h : F, ∀ P, α P = h := by
  simp only [exists_rational_shift_diagonal, LinearMap.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ => rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, funext fun P => (hh P).symm⟩

private def place_function_submodule_1 : Submodule k (Place_1 k F → F) where
  carrier := {α | ∀ P, α P ∈ P.R}
  add_mem' ha hb P := P.R.add_mem _ _ (ha P) (hb P)
  zero_mem' P := P.R.zero_mem
  smul_mem' c α hα P := by
    show c • α P ∈ P.R
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.coefficient_map_eq c) (hα P)

section PoleBoundData

variable [IsCurveFunctionField k F]


private theorem finite_places_failing_local_finrank_bound (int_109 : finite_place_support) (c : F) :
    {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 c}.Finite := by
  by_cases hc : c = 0
  · exact Set.Finite.subset Set.finite_empty fun P hP => hP (Or.inl hc)
  · exact (int_109 k F c hc).subset fun P hP h => hP (Or.inr (le_of_eq h.symm))

private theorem mul_mem_place_submodule (hM : intermediate_field_polynomial_condition_52) (int_109 : finite_place_support) (c : F) {α : Place_1 k F → F}
    (hα : α ∈ place_function_submodule k F) : (fun P => c * α P) ∈ place_function_submodule k F := by
  have h : place_function_submodule k F ≤ (place_function_submodule k F).comap
      (LinearMap.pi fun P : Place_1 k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P) := by
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine mem_place_submodule_of_finite_exceptions (((finite_places_failing_local_finrank_bound int_109 c).union hβ).subset fun P hP => ?_)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hP (by simpa using P.place_bound_const_mul hM h.1 h.2)
  exact h hα

private noncomputable def place_function_linear_map (hR : intermediate_field_polynomial_principle) : ↥(place_function_submodule k F) →ₗ[k] ↥(place_function_submodule k F) :=
  (LinearMap.pi fun P : Place_1 k F => place_linear_map P ∘ₗ LinearMap.proj P).restrict fun _ _ =>
    mem_place_submodule_of_finite_exceptions (Set.finite_empty.subset fun P hP =>
      hP ((hR k F P _).mp (local_part_mem P _)))

private noncomputable def place_function_mul (hM : intermediate_field_polynomial_condition_52) (int_109 : finite_place_support) (c : F) :
    ↥(place_function_submodule k F) →ₗ[k] ↥(place_function_submodule k F) :=
  (LinearMap.pi fun P : Place_1 k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P).restrict
    fun _ hα => mul_mem_place_submodule hM int_109 c hα


private def divisor_place_submodule (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (E : CartierDivisor k F) :
    Submodule k (Place_1 k F → F) where
  carrier := {α | ∀ P, P.finrank_le_sum_local_contributions (-(E P)) (α P)}
  add_mem' ha hb P := hA k F P _ _ _ (ha P) (hb P)
  zero_mem' P := Or.inl rfl
  smul_mem' c α hα P := by
    show P.finrank_le_sum_local_contributions _ (c • α P)
    rw [Algebra.smul_def]
    simpa using P.place_bound_const_mul hM (P.constant_regular_at_place hC c) (hα P)


private noncomputable def theta_to_place_linear_map (hI : intermediate_field_polynomial_property) (E : CartierDivisor k F) :
    ↥(galois_double_theta_translate k E) →ₗ[k] ↥(place_function_submodule k F) :=
  LinearMap.codRestrict (place_function_submodule k F) (LinearMap.pi fun _ : Place_1 k F => (galois_double_theta_translate k E).subtype)
    fun h => mem_place_submodule_of_finite_exceptions (E.support.finite_toSet.subset fun P hP => by
      by_contra hE
      have hle_121 : E P = 0 := by simpa using hE
      have := (hI k F E h).mp h.2 P
      rw [hle_121, neg_zero] at this
      exact hP this)


private theorem place_projection_apply (hR : intermediate_field_polynomial_principle) (v : ↥(place_function_submodule k F)) (P : Place_1 k F) :
    ((place_function_linear_map hR v : ↥(place_function_submodule k F)) : Place_1 k F → F) P = place_linear_map P ((v : Place_1 k F → F) P) :=
  rfl

private theorem place_function_mul_apply (hM : intermediate_field_polynomial_condition_52) (int_109 : finite_place_support) (c : F) (v : ↥(place_function_submodule k F))
    (P : Place_1 k F) :
    ((place_function_mul hM int_109 c v : ↥(place_function_submodule k F)) : Place_1 k F → F) P = c * (v : Place_1 k F → F) P :=
  rfl

private theorem zero_divisor_space_le_submodule (hR : intermediate_field_polynomial_principle) :
    divisor_section_space (0 : CartierDivisor k F) ≤ (place_function_submodule_1 : Submodule k (Place_1 k F → F)) :=
  Submodule.span_le.mpr fun _ hα P => (hR k F P _).mpr (by simpa using hα P)

private theorem submodule_le_place_functions (hR : intermediate_field_polynomial_principle) :
    (place_function_submodule_1 : Submodule k (Place_1 k F → F)) ≤ place_function_submodule k F :=
  fun _ hα => mem_place_submodule_of_finite_exceptions (Set.finite_empty.subset fun P hP => hP ((hR k F P _).mp (hα P)))

private theorem cartier_coefficient_eq_max (int_109 : finite_place_support) (c : F) (P : Place_1 k F) :
    element_cartier_divisor k c P = max 0 (-(P.valuation_pow_degree_le_of_total_degree_le c)) := by
  unfold element_cartier_divisor
  refine CartierDivisor.divisor_of_function_apply _ ?_ P
  by_cases hc : c = 0
  · subst hc
    simp [Place_1.valuation_eq_exp_neg_order]
  · exact (int_109 k F c hc).subset fun Q hQ h => hQ (by simp [h])

private theorem mem_range_of_diagonal (hI : intermediate_field_polynomial_property) (E : CartierDivisor k F) {v : ↥(place_function_submodule k F)}
    (wed_100 : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(E P)) ((v : Place_1 k F → F) P)) (hd : (v : Place_1 k F → F) ∈ exists_rational_shift_diagonal k F) :
    v ∈ LinearMap.range (theta_to_place_linear_map hI E) := by
  obtain ⟨h, hh⟩ := mem_diagonal_iff_1.mp hd
  have hL : h ∈ galois_double_theta_translate k E := (hI k F E h).mpr fun P => hh P ▸ wed_100 P
  exact ⟨⟨h, hL⟩, Subtype.ext (funext fun P => (hh P).symm)⟩

private theorem place_map_mem_diagonal (hM : intermediate_field_polynomial_condition_52) (int_109 : finite_place_support) (c : F) {v : ↥(place_function_submodule k F)}
    (wed_100 : (v : Place_1 k F → F) ∈ exists_rational_shift_diagonal k F) :
    ((place_function_mul hM int_109 c v : ↥(place_function_submodule k F)) : Place_1 k F → F) ∈ exists_rational_shift_diagonal k F := by
  obtain ⟨h, hh⟩ := mem_diagonal_iff_1.mp wed_100
  exact mem_diagonal_iff_1.mpr ⟨c * h, fun P => by rw [place_function_mul_apply, hh P]⟩

private theorem place_function_comap_bound (hI : intermediate_field_polynomial_property) (hF : polynomial_extension_condition_10) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle) (int_109 : finite_place_support) (c : F)
    (hQ : FiniteDimensional k (↥(place_function_submodule k F) ⧸ ((place_function_submodule_1 : Submodule k (Place_1 k F → F)).comap
      (place_function_submodule k F).subtype ⊔ (exists_rational_shift_diagonal k F).comap (place_function_submodule k F).subtype))) :
    ∃ W : Submodule k ↥(place_function_submodule k F), FiniteDimensional k W ∧
      ∀ a ∈ (place_function_submodule_1 : Submodule k (Place_1 k F → F)).comap (place_function_submodule k F).subtype,
        place_function_mul hM int_109 c a ∈ (place_function_submodule_1 : Submodule k (Place_1 k F → F)).comap (place_function_submodule k F).subtype ⊔ W := by
  have hE : ∀ P, element_cartier_divisor k c P = max 0 (-(P.valuation_pow_degree_le_of_total_degree_le c)) := cartier_coefficient_eq_max int_109 c
  let X := (divisor_place_submodule hM hA hC (element_cartier_divisor k c)).comap (place_function_submodule k F).subtype
  have h_le_5470 : (place_function_submodule_1 : Submodule k (Place_1 k F → F)).comap (place_function_submodule k F).subtype ≤ X := by
    intro v wed_100
    have hv' : ∀ P : Place_1 k F, (v : Place_1 k F → F) P ∈ P.R := wed_100
    show ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(element_cartier_divisor k c P)) ((v : Place_1 k F → F) P)
    intro P
    exact P.place_order_antitone (by rw [hE]; exact neg_nonpos.mpr (le_max_left _ _)) ((hR k F P _).mp (hv' P))
  have := hF k F (element_cartier_divisor k c)
  have hXB : FiniteDimensional k ↥(X ⊓ (exists_rational_shift_diagonal k F).comap (place_function_submodule k F).subtype) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (theta_to_place_linear_map hI (element_cartier_divisor k c)))
      fun v wed_100 => mem_range_of_diagonal hI _ wed_100.1 wed_100.2
  obtain ⟨W, hW, h_le_2645⟩ := exists_finite_dimensional_supplement _ _ X h_le_5470 hQ hXB
  refine ⟨W, hW, fun a ha => h_le_2645 ?_⟩
  have ha' : ∀ P : Place_1 k F, (a : Place_1 k F → F) P ∈ P.R := ha
  show ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(element_cartier_divisor k c P)) (c * (a : Place_1 k F → F) P)
  intro P
  have h := P.place_bound_const_mul hM (Or.inr le_rfl : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le c) c) ((hR k F P _).mp (ha' P))
  refine P.place_order_antitone ?_ h
  rw [hE]
  have := le_max_right 0 (-(P.valuation_pow_degree_le_of_total_degree_le c))
  omega

private noncomputable def place_linear_map_1 (P : Place_1 k F) (f g : F) : F →ₗ[k] F :=
  place_linear_map P ∘ₗ LinearMap.mulLeft k f ∘ₗ place_linear_map P ∘ₗ LinearMap.mulLeft k g -
    place_linear_map P ∘ₗ LinearMap.mulLeft k g ∘ₗ place_linear_map P ∘ₗ LinearMap.mulLeft k f

omit [IsCurveFunctionField k F] in
private theorem local_correction_mem_valuation_ring (P : Place_1 k F) (f g u : F) : place_linear_map_1 P f g u ∈ P.R := by
  simp only [place_linear_map_1, LinearMap.sub_apply, LinearMap.comp_apply]
  exact sub_mem (local_part_mem P _) (local_part_mem P _)

omit [IsCurveFunctionField k F] in
private theorem local_correction_eq_zero (P : Place_1 k F) {f g u : F} (hf : f ∈ P.R) (hg : g ∈ P.R)
    (hu : u ∈ P.R) : place_linear_map_1 P f g u = 0 := by
  simp only [place_linear_map_1, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [place_projection_of_mem P (mul_mem hg hu), place_projection_of_mem P (mul_mem hf (mul_mem hg hu)),
    place_projection_of_mem P (mul_mem hf hu), place_projection_of_mem P (mul_mem hg (mul_mem hf hu))]
  ring

omit [IsCurveFunctionField k F] in
private theorem local_pairing_mul_self_eq_zero (P : Place_1 k F) {f g : F} (hf : f ∈ P.R) (hg : g ∈ P.R) :
    place_linear_map_1 P f g * place_linear_map_1 P f g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  exact local_correction_eq_zero P hf hg (local_correction_mem_valuation_ring P f g v)

omit [IsCurveFunctionField k F] in
private theorem endomorphism_scalar_eq_zero_of_square_zero (hT : valuation_compatibility_3) (φ : F →ₗ[k] F) (h : φ * φ = 0) :
    endomorphism_scalar φ = 0 := by
  have ten_101 : ∀ v, (φ ^ 2) v ∈ (⊥ : Submodule k F) := fun v => by simp [pow_two, h]
  have hinv : ∀ v ∈ (⊥ : Submodule k F), φ v ∈ (⊥ : Submodule k F) := fun v wed_100 => by
    rw [Submodule.mem_bot] at wed_100 ⊢
    rw [wed_100, map_zero]
  rw [(hT k F φ ⊥ 2 hinv inferInstance ten_101).2, Subsingleton.elim (φ.restrict hinv) 0, map_zero]

end PoleBoundData

theorem valuation_condition_of_subfield_polynomial : finite_place_support → valuation_extension_condition_126 := by
  intro int_109 hV hL hT h_loc_4634 _ hI hF hM hA hC hR _ _ _ k F _ _ _ _ Φ f
  let A : Submodule k ↥(place_function_submodule k F) :=
    (place_function_submodule_1 : Submodule k (Place_1 k F → F)).comap (place_function_submodule k F).subtype
  let B : Submodule k ↥(place_function_submodule k F) := (exists_rational_shift_diagonal k F).comap (place_function_submodule k F).subtype
  let π := place_function_linear_map (k := k) (F := F) hR
  let mF := place_function_mul (k := k) hM int_109 f
  let mem_span_variables_of_constant_coeff_zero := place_function_mul (k := k) hM int_109 Φ.x
  have h_mem_2018 : ∀ v, π v ∈ A := fun v P => local_part_mem P _
  have h_mem_180 : ∀ v ∈ A, π v = v := fun v wed_100 => Subtype.ext (funext fun P => place_projection_of_mem P (wed_100 P))
  have := hF k F 0
  have hAB : FiniteDimensional k ↥(A ⊓ B) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (theta_to_place_linear_map hI (0 : CartierDivisor k F)))
      fun v wed_100 => mem_range_of_diagonal hI _ (fun P => by simpa using (hR k F P _).mp (wed_100.1 P)) wed_100.2
  obtain ⟨γ, hγ⟩ := h_loc_4634 k F
  have h_loc_19459 := (hγ 0).1
  have hle : Submodule.comap (place_function_submodule k F).subtype (divisor_section_space (0 : CartierDivisor k F) ⊔ exists_rational_shift_diagonal k F) ≤ A ⊔ B := by
    intro v wed_100
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp wed_100
    have ha' : a ∈ (place_function_submodule_1 : Submodule k (Place_1 k F → F)) := zero_divisor_space_le_submodule hR ha
    have h_le_6884 : a ∈ place_function_submodule k F := submodule_le_place_functions hR ha'
    have h_loc_5200 : b ∈ place_function_submodule k F := by
      have hb' : b = (v : Place_1 k F → F) - a := eq_sub_of_add_eq' hab
      rw [hb']
      exact sub_mem v.2 h_le_6884
    exact Submodule.mem_sup.mpr ⟨⟨a, h_le_6884⟩, ha', ⟨b, h_loc_5200⟩, hb, Subtype.ext hab⟩
  have hQ : FiniteDimensional k (↥(place_function_submodule k F) ⧸ (A ⊔ B)) :=
    Module.Finite.of_surjective (Submodule.mapQ _ (A ⊔ B) LinearMap.id fun v wed_100 => hle wed_100)
      fun y => Submodule.Quotient.induction_on _ y fun x => ⟨Submodule.Quotient.mk x, rfl⟩
  have hcomm : mF ∘ₗ mem_span_variables_of_constant_coeff_zero = mem_span_variables_of_constant_coeff_zero ∘ₗ mF := LinearMap.ext fun v => Subtype.ext (funext fun P => by
    simp only [LinearMap.comp_apply]
    rw [place_function_mul_apply, place_function_mul_apply, place_function_mul_apply, place_function_mul_apply]
    ring)
  obtain ⟨-, h_mem_816⟩ := hV k ↥(place_function_submodule k F) A B π mF mem_span_variables_of_constant_coeff_zero h_mem_2018 h_mem_180 hAB hQ
    (fun _ wed_100 => place_map_mem_diagonal hM int_109 f wed_100) (fun _ wed_100 => place_map_mem_diagonal hM int_109 Φ.x wed_100) hcomm
    (place_function_comap_bound hI hF hM hA hC hR int_109 f hQ) (place_function_comap_bound hI hF hM hA hC hR int_109 Φ.x hQ)
  have h_loc_4856 : ∀ v P, ((π ∘ₗ mF ∘ₗ π ∘ₗ mem_span_variables_of_constant_coeff_zero - π ∘ₗ mem_span_variables_of_constant_coeff_zero ∘ₗ π ∘ₗ mF) v : Place_1 k F → F) P =
      place_linear_map_1 P f Φ.x ((v : Place_1 k F → F) P) := fun _ _ => rfl
  have hfin := (finite_places_failing_local_finrank_bound (k := k) int_109 f).union (finite_places_failing_local_finrank_bound (k := k) int_109 Φ.x)
  have hnS : ∀ P ∉ hfin.toFinset, f ∈ P.R ∧ Φ.x ∈ P.R := fun P hP => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
    exact ⟨(hR k F P f).mpr hP.1, (hR k F P _).mpr hP.2⟩
  have hres : ∀ P, endomorphism_scalar (place_linear_map_1 P f Φ.x) = Φ.exists_residue_specialization P f := fun P => by
    have h := (hL k F Φ P f Φ.x (place_linear_map P) (local_part_mem P) fun _ wed_100 => place_projection_of_mem P wed_100).2
    rw [Φ.hD, mul_one] at h
    exact h
  obtain ⟨-, hsum⟩ := place_operator_finite_support hT _ (fun P => place_linear_map_1 P f Φ.x) h_loc_4856 hfin.toFinset
    (fun P hP => local_pairing_mul_self_eq_zero P (hnS P hP).1 (hnS P hP).2)
    (fun P _ => (hL k F Φ P f Φ.x (place_linear_map P) (local_part_mem P) fun _ wed_100 => place_projection_of_mem P wed_100).1)
  refine ⟨hfin.toFinset, fun P hP => ?_, ?_⟩
  · rw [← hres P]
    exact endomorphism_scalar_eq_zero_of_square_zero hT _ (local_pairing_mul_self_eq_zero P (hnS P hP).1 (hnS P hP).2)
  · calc ∑ P ∈ hfin.toFinset, Φ.exists_residue_specialization P f
        = ∑ P ∈ hfin.toFinset, endomorphism_scalar (place_linear_map_1 P f Φ.x) :=
          (Finset.sum_congr rfl fun P _ => hres P).symm
      _ = endomorphism_scalar (π ∘ₗ mF ∘ₗ π ∘ₗ mem_span_variables_of_constant_coeff_zero - π ∘ₗ mem_span_variables_of_constant_coeff_zero ∘ₗ π ∘ₗ mF) := hsum.symm
      _ = 0 := h_mem_816

end w_arith.IntermediateFieldIndependence_2
