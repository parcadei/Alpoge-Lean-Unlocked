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

theorem local_transfer_of_unique_support {e : Moc_101 A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    local_transfer_compatible e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun eva_108 => h (h0 ω z eva_108)

theorem local_transfer_compatible.tendsto_of_flat_valuation_transfer {e : Moc_101 A} {ψ : A → ∀ l, e.X l} (h : local_transfer_compatible e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem local_transfer_compatible.eq {e : Moc_101 A} {ψ : A → ∀ l, e.X l} (h : local_transfer_compatible e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun eva_108 => hz ((h ω z).trans (ite_eq_right eva_108))

section tell
variable {e : Moc_101 A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv)

def point_mass_coordinates (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.weightless_point_mass_sum M scaled_pair_sum q).X l := Sum.rec (ψ ω) fun p => scaled_pair_sum p ω

theorem local_transfer_compatible.weightless_point_mass_sum (h : local_transfer_compatible e ψ) : local_transfer_compatible (e.weightless_point_mass_sum M scaled_pair_sum q) (point_mass_coordinates M scaled_pair_sum q ψ) := by
  refine local_transfer_of_unique_support (fun ω => (ite_eq_left fun _ => rfl).trans (h.tendsto_of_flat_valuation_transfer ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = scaled_pair_sum p ω := not_not.1 fun eva_108 => hz (ite_eq_right eva_108)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem norm_sum_restrict_left (ω : A) : (e.weightless_point_mass_sum M scaled_pair_sum q).norm_sum_le_homogeneous_card (point_mass_coordinates M scaled_pair_sum q ψ ω) = e.norm_sum_le_homogeneous_card (ψ ω) :=
  congrArg (· + e.wei_121) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section eval_sum_elim_eq_algebra_map_mul
variable [Fintype ι] {a : ι → Moc_101 A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def family_transfer_section (a : ι → Moc_101 A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (Moc_101.eval_sum_elim_eq_algebra_map_mul a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem transfer_section_evaluation (i : ι) (ω : A) (l : (a i).L) : family_transfer_section a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem transfer_section_of_ne {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : family_transfer_section a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem family_transfer_section_mem (h : ∀ i, local_transfer_compatible (a i) (ψ i)) : local_transfer_compatible (Moc_101.eval_sum_elim_eq_algebra_map_mul a) (family_transfer_section a ψ) := by
  classical
  refine local_transfer_of_unique_support (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => transfer_section_of_ne hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ eva_108 => ?_) (by simp)).trans
      ((ite_eq_left fun l => transfer_section_evaluation i ω l).trans ((h i).tendsto_of_flat_valuation_transfer ω))
    exact ite_eq_right fun hx => eva_108 (funext fun l => Option.some.inj ((hx l).symm.trans (transfer_section_evaluation i ω l)))
  · have h1 : z none = i := not_not.1 fun eva_108 => hz (ite_eq_right eva_108)
    have coordinate_height_bound_one := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun eva_108 => coordinate_height_bound_one (ite_eq_right eva_108)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => coordinate_height_bound_one ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun eva_108 => hx (ite_eq_right eva_108)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (transfer_section_evaluation j ω l).symm
      · exact (h2 j l hj).trans (transfer_section_of_ne hj ω l).symm

theorem family_transfer_section_norm (i : ι) (ω : A) : (Moc_101.eval_sum_elim_eq_algebra_map_mul a).norm_sum_le_homogeneous_card (family_transfer_section a ψ (i, ω)) = (a i).norm_sum_le_homogeneous_card (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).wei_121) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (transfer_section_evaluation i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (transfer_section_of_ne hj ω l)

theorem section_eq_some_imp {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : family_transfer_section a ψ (i, ω) (some ⟨i, l⟩) = family_transfer_section a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun eva_108 => by
    cases ((transfer_section_evaluation i ω l).symm.trans h).trans (transfer_section_of_ne eva_108 ω' l)
  exact ⟨rfl, Option.some.inj (((transfer_section_evaluation i ω l).symm.trans h).trans (transfer_section_evaluation i ω' l))⟩

theorem family_transfer_section_congr_1 {a' : ι → Moc_101 A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : family_transfer_section a' ψ' s (some ⟨j, l'⟩) = family_transfer_section a' ψ' s' (some ⟨j, l'⟩)) :
    family_transfer_section a ψ s (some ⟨j, l⟩) = family_transfer_section a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := section_eq_some_imp h
    exact (transfer_section_evaluation j ω l).trans ((congrArg some (hl _ _ h2)).trans (transfer_section_evaluation j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (section_eq_some_imp h.symm).1
    exact (transfer_section_of_ne hi ω l).trans (transfer_section_of_ne hi' ω' l).symm
end eval_sum_elim_eq_algebra_map_mul

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : Moc_101 B} {u : Moc_101 A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def modular_pair_assignment (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (matrix_relation_of_modular_compatibility s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem modular_compatibility_section (k : B → A → ℚ) (ht : local_transfer_compatible t χ) (hu : local_transfer_compatible u ψ) :
    weighted_joint_law (matrix_relation_of_modular_compatibility s t u k) (fun σ => k σ.1 σ.2) (modular_pair_assignment s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.tendsto_of_flat_valuation_transfer β) (hu.tendsto_of_flat_valuation_transfer α)).trans (by ring)
  · by_contra eva_108
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 eva_108
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem sum_transfer_norm_eq_add (k : B → A → ℚ) (σ : B × A) :
    (matrix_relation_of_modular_compatibility s t u k).norm_sum_le_homogeneous_card (modular_pair_assignment s k χ ψ σ) = t.norm_sum_le_homogeneous_card (χ σ.1) + u.norm_sum_le_homogeneous_card (ψ σ.2) :=
  (congrArg (· + (t.wei_121 + u.wei_121)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : Moc_101 A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def paired_trace_assignment (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (exi_114 s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem weighted_joint_law_identity (ht : local_transfer_compatible t χ) (hu : local_transfer_compatible u ψ) : weighted_joint_law (exi_114 s t u) (fun _ => 1) (paired_trace_assignment s χ ψ) := by
  classical
  have h := (modular_compatibility_section s (fun β α => if β = α then 1 else 0) ht hu).exists_algebraically_closed_lift (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem joint_entropy_lower_bound (ω : A) :
    (exi_114 s t u).norm_sum_le_homogeneous_card (paired_trace_assignment s χ ψ ω) = t.norm_sum_le_homogeneous_card (χ ω) + u.norm_sum_le_homogeneous_card (ψ ω) - s * Real.log (Fintype.card A) :=
  (up_apply _ _ _).trans (congrArg (· + _) (sum_transfer_norm_eq_add s _ (ω, ω)))
end pair

section homogeneous_zero_of_linear_tests
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → Moc_101 A} {a : ι → Moc_101 A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def homogeneous_test_section (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (homogeneous_zero_of_linear_tests s b a m).X v := Sum.rec (family_transfer_section b χ (σ.1.1, σ.2)) (family_transfer_section a ψ (σ.1.2, σ.2))

theorem weighted_matrix_configuration (hb : ∀ k, local_transfer_compatible (b k) (χ k)) (ha : ∀ i, local_transfer_compatible (a i) (ψ i)) :
    weighted_joint_law (homogeneous_zero_of_linear_tests s b a m) (fun σ => m σ.1.1 σ.1.2) (homogeneous_test_section s m χ ψ) := by
  classical
  have h := (modular_compatibility_section s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (family_transfer_section_mem hb) (family_transfer_section_mem ha)).exists_algebraically_closed_lift
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem combined_weight_eq_sub_log (σ : (κ × ι) × A) : (homogeneous_zero_of_linear_tests s b a m).norm_sum_le_homogeneous_card (homogeneous_test_section s m χ ψ σ) =
    (b σ.1.1).norm_sum_le_homogeneous_card (χ _ σ.2) + (a σ.1.2).norm_sum_le_homogeneous_card (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← family_transfer_section_norm (ψ := χ), ← family_transfer_section_norm (ψ := ψ)]
  exact (up_apply _ _ _).trans (congrArg (· + _) (sum_transfer_norm_eq_add s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem scaled_pair_matrix_identity {M : Type} {scaled_pair_sum : A → M} {p : double_block_equiv}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → scaled_pair_sum ω = scaled_pair_sum ω') :
    block_sum_compatible (homogeneous_zero_of_linear_tests s b a m) (homogeneous_test_section s m χ ψ) p fun σ => (σ.1.2, scaled_pair_sum σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, outside_exceptional_primes⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := section_eq_some_imp (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (outside_exceptional_primes _ _ h2)

theorem shifted_matrix_configuration {M : Type} {scaled_pair_sum : A → M} {p : double_block_equiv}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → scaled_pair_sum ω = scaled_pair_sum ω') :
    block_sum_compatible (homogeneous_zero_of_linear_tests s b a m) (homogeneous_test_section s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, scaled_pair_sum σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, outside_exceptional_primes⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := section_eq_some_imp (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (outside_exceptional_primes _ _ h2)
end homogeneous_zero_of_linear_tests

end Ari_102.FiniteConfigurations.FiniteBlockFamilies
