module

public import P.PrimeDegreeBoundsMapCastIntMatrix_M40620
public import P.VariableConditionExtend_M12880

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteBlockFamilies

variable {A B ι κ : Type}

def local_transfer_compatible (e : Moc_101 A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem local_transfer_of_unique_support {e : Moc_101 A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1)
    (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) : local_transfer_compatible e ψ := by
  intro ω z
  split_ifs with hz
  · exact hz ▸ h1 ω
  · exact not_not.1 fun h => hz (h0 ω z h)

theorem local_transfer_compatible.tendsto_of_flat_valuation_transfer {e : Moc_101 A} {ψ : A → ∀ l, e.X l} (h : local_transfer_compatible e ψ) (ω : A) : e.T ω (ψ ω) = 1 := by
  rw [h, ite_eq_left rfl]

theorem local_transfer_compatible.eq {e : Moc_101 A} {ψ : A → ∀ l, e.X l} (h : local_transfer_compatible e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) :
    z = ψ ω :=
  not_not.1 fun eva_108 => hz (by rw [h, ite_eq_right eva_108])

section tell
variable {e : Moc_101 A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type)
  [∀ p, Fintype (M p)] (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv)

def point_mass_coordinates (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.weightless_point_mass_sum M scaled_pair_sum q).X l :=
  Sum.rec (ψ ω) fun p => scaled_pair_sum p ω

theorem local_transfer_compatible.weightless_point_mass_sum (h : local_transfer_compatible e ψ) : local_transfer_compatible (e.weightless_point_mass_sum M scaled_pair_sum q) (point_mass_coordinates M scaled_pair_sum q ψ) := by
  refine local_transfer_of_unique_support (fun ω => (ite_eq_left fun _ => rfl).trans (h.tendsto_of_flat_valuation_transfer ω)) fun ω z hz => ?_
  by_cases hp : ∀ p, z (.inr p) = scaled_pair_sum p ω
  · have e1 := h.eq ((ite_eq_left hp).symm.trans_ne hz)
    funext v
    cases v with
    | inl l => exact congrFun e1 l
    | inr p => exact hp p
  · exact absurd (ite_eq_right hp) hz

theorem norm_sum_restrict_left (ω : A) : (e.weightless_point_mass_sum M scaled_pair_sum q).norm_sum_le_homogeneous_card (point_mass_coordinates M scaled_pair_sum q ψ ω) = e.norm_sum_le_homogeneous_card (ψ ω) := by
  simp only [Moc_101.norm_sum_le_homogeneous_card]
  erw [Fintype.sum_sum_type]
  simp [Moc_101.weightless_point_mass_sum, point_mass_coordinates]
end tell

section eval_sum_elim_eq_algebra_map_mul
variable [Fintype ι] {a : ι → Moc_101 A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def family_transfer_section (a : ι → Moc_101 A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (Moc_101.eval_sum_elim_eq_algebra_map_mul a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem transfer_section_evaluation (i : ι) (ω : A) (l : (a i).L) :
    family_transfer_section a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem transfer_section_of_ne {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) :
    family_transfer_section a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem family_transfer_section_mem (h : ∀ i, local_transfer_compatible (a i) (ψ i)) : local_transfer_compatible (Moc_101.eval_sum_elim_eq_algebra_map_mul a) (family_transfer_section a ψ) := by
  refine local_transfer_of_unique_support (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans <| (ite_eq_left fun j l hj => transfer_section_of_ne hj ω l).trans <|
      (sum_eq_single (ψ i ω) ?_ (by simp)).trans <|
      (ite_eq_left fun l => transfer_section_evaluation i ω l).trans ((h i).tendsto_of_flat_valuation_transfer ω)
    refine fun x _ hx => ite_eq_right fun hl => hx (funext fun l => ?_)
    exact (Option.some.inj ((transfer_section_evaluation i ω l).symm.trans (hl l))).symm
  · simp only [Moc_101.eval_sum_elim_eq_algebra_map_mul, FiniteVariableFamily.partial_assignment_value] at hz
    split_ifs at hz with h1 h2
    · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
      have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun h3 => hx (ite_eq_right h3)
      obtain rfl := (h i).eq ((ite_eq_left h3).symm.trans_ne hx)
      funext o
      rcases o with _ | ⟨j, l⟩
      · exact h1
      · by_cases hj : j = i
        · subst hj
          rw [h3 l, transfer_section_evaluation]
        · rw [h2 j l hj, transfer_section_of_ne hj]
    all_goals exact absurd rfl hz

theorem family_transfer_section_norm (i : ι) (ω : A) : (Moc_101.eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card (family_transfer_section a ψ (i, ω)) = (a i).norm_sum_le_homogeneous_card (ψ i ω) := by
  simp only [Moc_101.norm_sum_le_homogeneous_card]
  erw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i]
  · simp [Moc_101.eval_sum_elim_eq_algebra_map_mul, family_transfer_section, add_comm]
  · exact fun j _ hj => sum_eq_zero fun y _ =>
      congrArg (fun o => Option.elim o 0 ((a j).wt y)) (transfer_section_of_ne hj ω y)
  · exact fun h => absurd (mem_univ i) h

theorem section_eq_some_imp {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : family_transfer_section a ψ (i, ω) (some ⟨i, l⟩) = family_transfer_section a ψ s' (some ⟨i, l⟩)) :
    i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  rw [transfer_section_evaluation] at h
  by_cases hi : i = j
  · subst hi
    rw [transfer_section_evaluation] at h
    exact ⟨rfl, Option.some.inj h⟩
  · rw [transfer_section_of_ne hi] at h
    cases h

theorem family_transfer_section_congr_1 {a' : ι → Moc_101 A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L}
    {l' : (a' j).L} (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : family_transfer_section a' ψ' s (some ⟨j, l'⟩) = family_transfer_section a' ψ' s' (some ⟨j, l'⟩)) :
    family_transfer_section a ψ s (some ⟨j, l⟩) = family_transfer_section a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨h1, h2⟩ := section_eq_some_imp h
    dsimp only at h1 h2
    subst h1
    rw [transfer_section_evaluation, transfer_section_evaluation, hl _ _ h2]
  · have hi' : j ≠ i' := by
      rintro rfl
      rw [transfer_section_of_ne hi, transfer_section_evaluation] at h
      cases h
    rw [transfer_section_of_ne hi, transfer_section_of_ne hi']
end eval_sum_elim_eq_algebra_map_mul

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : Moc_101 B} {u : Moc_101 A} {χ : B → ∀ l, t.X l}
  {ψ : A → ∀ l, u.X l}

def modular_pair_assignment (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) :
    ∀ v, (matrix_relation_of_modular_compatibility s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem modular_compatibility_section (k : B → A → ℚ) (ht : local_transfer_compatible t χ) (hu : local_transfer_compatible u ψ) :
    weighted_joint_law (matrix_relation_of_modular_compatibility s t u k) (fun σ => k σ.1 σ.2) (modular_pair_assignment s k χ ψ) := by
  intro z
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  have e : z = modular_pair_assignment s k χ ψ (β, α) ↔
      (fun l => z (.inl l) : ∀ l, t.X l) = χ β ∧ (fun l => z (.inr l) : ∀ l, u.X l) = ψ α := by
    refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext fun v => ?_⟩
    cases v with
    | inl l => exact congrFun h1 l
    | inr l => exact congrFun h2 l
  refine (congrArg₂ (fun x y => k β α * x * y) (ht β _) (hu α _)).trans ?_
  by_cases h1 : (fun l => z (.inl l) : ∀ l, t.X l) = χ β
  · by_cases h2 : (fun l => z (.inr l) : ∀ l, u.X l) = ψ α
    · rw [ite_eq_left (e.2 ⟨h1, h2⟩)]
      exact (congrArg₂ (fun x y => k β α * x * y) (ite_eq_left h1) (ite_eq_left h2)).trans (by simp)
    · rw [ite_eq_right fun h => h2 (e.1 h).2]
      exact (congrArg (k β α * _ * ·) (ite_eq_right h2)).trans (mul_zero _)
  · rw [ite_eq_right fun h => h1 (e.1 h).1]
    exact (congrArg (fun x => k β α * x * _) (ite_eq_right h1)).trans (by simp)

theorem sum_transfer_norm_eq_add (k : B → A → ℚ) (σ : B × A) :
    (matrix_relation_of_modular_compatibility s t u k).norm_sum_le_homogeneous_card (modular_pair_assignment s k χ ψ σ) = t.norm_sum_le_homogeneous_card (χ σ.1) + u.norm_sum_le_homogeneous_card (ψ σ.2) := by
  simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card, Moc_101.norm_sum_le_homogeneous_card]
  erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _
end link

section pair
variable [Fintype A] (s : ℝ) {t u : Moc_101 A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def paired_trace_assignment (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (exi_114 s t u).X v :=
  Sum.rec (χ ω) (ψ ω)

open Classical in
theorem weighted_joint_law_identity (ht : local_transfer_compatible t χ) (hu : local_transfer_compatible u ψ) :
    weighted_joint_law (exi_114 s t u) (fun _ => 1) (paired_trace_assignment s χ ψ) := by
  refine weighted_joint_law.up ?_ _
  have h := (modular_compatibility_section s (fun β α => if β = α then 1 else 0) ht hu).exists_algebraically_closed_lift
    (f := fun ω : A => (ω, ω)) (fun _ _ e => congrArg Prod.fst e)
    fun σ hσ => ite_eq_right fun e => hσ ⟨σ.1, Prod.ext rfl e⟩
  have e : (fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ (fun ω => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem joint_entropy_lower_bound (ω : A) :
    (exi_114 s t u).norm_sum_le_homogeneous_card (paired_trace_assignment s χ ψ ω) =
      t.norm_sum_le_homogeneous_card (χ ω) + u.norm_sum_le_homogeneous_card (ψ ω) - s * Real.log (Fintype.card A) := by
  refine (up_apply _ _ _).trans ?_
  rw [sub_eq_add_neg]
  exact congrArg (· + _) (sum_transfer_norm_eq_add s _ (ω, ω))
end pair

section homogeneous_zero_of_linear_tests
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → Moc_101 A} {a : ι → Moc_101 A}
  (m : Matrix κ ι ℚ) {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def homogeneous_test_section (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (homogeneous_zero_of_linear_tests s b a m).X v := Sum.rec (family_transfer_section b χ (σ.1.1, σ.2)) (family_transfer_section a ψ (σ.1.2, σ.2))

open Classical in
theorem weighted_matrix_configuration (hb : ∀ k, local_transfer_compatible (b k) (χ k)) (ha : ∀ i, local_transfer_compatible (a i) (ψ i)) :
    weighted_joint_law (homogeneous_zero_of_linear_tests s b a m) (fun σ => m σ.1.1 σ.1.2) (homogeneous_test_section s m χ ψ) := by
  refine weighted_joint_law.up ?_ _
  have h := (modular_compatibility_section s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (family_transfer_section_mem hb)
    (family_transfer_section_mem ha)).exists_algebraically_closed_lift (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
      (congrArg (·.1.2) e))
    fun σ hσ => ite_eq_right fun e => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl e)⟩
  have e : (fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      (fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem combined_weight_eq_sub_log (σ : (κ × ι) × A) : (homogeneous_zero_of_linear_tests s b a m).norm_sum_le_homogeneous_card (homogeneous_test_section s m χ ψ σ) =
    (b σ.1.1).norm_sum_le_homogeneous_card (χ _ σ.2) + (a σ.1.2).norm_sum_le_homogeneous_card (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  refine (up_apply _ _ _).trans ?_
  rw [sub_eq_add_neg]
  refine congrArg (· + _) ((sum_transfer_norm_eq_add s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))).trans ?_)
  rw [family_transfer_section_norm, family_transfer_section_norm]

theorem scaled_pair_matrix_identity {M : Type} {scaled_pair_sum : A → M} {p : double_block_equiv}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → scaled_pair_sum ω = scaled_pair_sum ω') :
    block_sum_compatible (homogeneous_zero_of_linear_tests s b a m) (homogeneous_test_section s m χ ψ) p fun σ => (σ.1.2, scaled_pair_sum σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.2
  obtain ⟨e1, e2⟩ := section_eq_some_imp (a := a) (ψ := ψ) (ω := σ.2) (s' := (σ'.1.2, σ'.2)) (l := l)
    (H (.inr (some ⟨σ.1.2, l⟩)) hp)
  exact Prod.ext e1 (hl _ _ e2)

theorem shifted_matrix_configuration {M : Type} {scaled_pair_sum : A → M} {p : double_block_equiv}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → scaled_pair_sum ω = scaled_pair_sum ω') :
    block_sum_compatible (homogeneous_zero_of_linear_tests s b a m) (homogeneous_test_section s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, scaled_pair_sum σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.1
  obtain ⟨e1, e2⟩ := section_eq_some_imp (a := b) (ψ := χ) (ω := σ.2) (s' := (σ'.1.1, σ'.2)) (l := l)
    (H (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + !₂[0, s]) hp))
  exact Prod.ext e1 (hl _ _ e2)
end homogeneous_zero_of_linear_tests

end Ari_102.FiniteConfigurations.FiniteBlockFamilies
