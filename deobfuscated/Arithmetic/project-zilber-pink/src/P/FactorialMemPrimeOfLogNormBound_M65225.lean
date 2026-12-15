module

public import P.FgAdjoinAndIsTranscendenceBasis_M89947

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1

section tot
variable (a : FiniteVariableFamily) {M : Type} [Fintype M] (v₀ : a.V)

private theorem extended_family_value {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → double_block_equiv)
    (z) : (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card fun v => z (.inl v) := by
  change (∑ v : a.V ⊕ Q, _) + _ = _
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.variable_condition_extend, Fintype.sum_sum_type]

private theorem composite_weight_sum (c : a.X v₀ → M) (Y : M → FiniteVariableFamily)
    (z : ∀ v, (a.substitute_variable_family v₀ c Y).X v) : (a.substitute_variable_family v₀ c Y).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).wei_121 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.substitute_variable_family, Fintype.sum_sum_type, sum_add_distrib, sum_dite_eq']
  ring

end tot

def triv : FiniteVariableFamily := FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (V := Empty) Unit Empty.elim

theorem trivial_weight_eq_one (x) : triv.T x = 1 := by simp [triv, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]

theorem trivial_parameter_ne_zero : triv.T ≠ 0 := fun h => by
  simpa [trivial_weight_eq_one] using congrFun h fun e => Empty.elim e

namespace WeightedIrreducibilityBounds
variable {H : FinitelyIndexedTypes} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def transfer_coordinates (H : FinitelyIndexedTypes) (K : Type) [Fintype K] : WeightedIrreducibilityBounds H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : WeightedIrreducibilityBounds H K') (Z : WeightedIrreducibilityBounds H K) (h s : ℝ)

def factorial_mem_prime_of_log_norm_bound : Bool → FiniteVariableFamily := Bool.rec triv (P.finite_variable_family_of_weighted_bounds h h)

def etale_solution_iff : FiniteVariableFamily := ((transfer_coordinates H K ⊞ Z).finite_variable_family_of_weighted_bounds h s).substitute_variable_family .o (scaled_pair_sum (transfer_coordinates H K) Z h s .o) (factorial_mem_prime_of_log_norm_bound P h)

def finite_variable_family_2 : FiniteVariableFamily := ((P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).finite_variable_family_of_weighted_bounds h s).variable_condition_extend .o (scaled_pair_sum (P.homogeneous_span_bound_of_nullstellensatz K) Z h s .o) H.d

def assemble_variable_assignment (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (β : H.L → Bool) : ∀ v, (finite_variable_family_2 P Z h s).X v := Sum.rec (MarkedLabel.assemble_indexed_family a b k x) β

def assemble_etale_solution (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (y : ∀ v, Option ((P.finite_variable_family_of_weighted_bounds h h).X v)) : ∀ v, (etale_solution_iff P Z h s).X v :=
  Sum.rec (MarkedLabel.assemble_indexed_family a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem exists_variable_assignment (x : ∀ v, (finite_variable_family_2 P Z h s).X v) :
    ∃ a b k y β, x = assemble_variable_assignment P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.local_valuation_transfer_of_variable_family l)), fun l => x (.inr l),
    funext fun v => by rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem exists_split_assignment (x : ∀ v, (etale_solution_iff P Z h s).X v) : ∃ a b k x' y, x = assemble_etale_solution P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.local_valuation_transfer_of_variable_family l)),
    fun v => x (.inr ⟨true, v⟩), funext fun v => by
      rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩ <;> first | rfl | exact Empty.elim v⟩

def partial_variable_assignment (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.finite_variable_family_of_weighted_bounds h h).X v) :=
  MarkedLabel.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2))
    fun l => if β l then some (x l) else none

def coordinate_switch (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l :=
  fun l => if β l then H.blank l else x l

def split (x : ∀ v, (finite_variable_family_2 P Z h s).X v) : ∀ v, (etale_solution_iff P Z h s).X v :=
  assemble_etale_solution P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z)))
    (x (.inl .t)) (coordinate_switch (fun l => x (.inl (.local_valuation_transfer_of_variable_family l))) fun l => x (.inr l))
    (partial_variable_assignment P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.local_valuation_transfer_of_variable_family l))) fun l => x (.inr l))

theorem split_assemble_variable_assignment (a b k x β) : split P Z h s (assemble_variable_assignment P Z h s a b k x β) =
    assemble_etale_solution P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (coordinate_switch x β) (partial_variable_assignment P Z h a b x β) :=
  rfl

theorem split_locality : Loc (finite_variable_family_2 P Z h s) (etale_solution_iff P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ hx
  · exact congrArg (Sum.map (fun _ => ()) id) (hx (.inl .o) rfl)
  · exact congrArg (Sum.map (·.2) id) (hx (.inl .z) rfl)
  · exact hx (.inl .t) rfl
  · exact congrArg₂ (fun (c : Bool) y => if c then H.blank l else y) (hx (.inr l) rfl)
      (hx (.inl (.local_valuation_transfer_of_variable_family l)) rfl)
  · exact Empty.elim v
  rcases v with _ | _ | _ | l
  · exact congrArg Sum.getLeft? (hx (.inl .o) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1))
      (hx (.inl .z) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2))
      (hx (.inl .z) rfl)
  · exact congrArg₂ (fun (c : Bool) (y : H.X l) => if c then some y else none) (hx (.inr l) rfl)
      (hx (.inl (.local_valuation_transfer_of_variable_family l)) rfl)

theorem split_injective : Function.Injective (split P Z h s) := by
  intro x₁ x₂ he
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_variable_assignment P Z h s x₁
  obtain ⟨a', b', k', x', β', rfl⟩ := exists_variable_assignment P Z h s x₂
  have e := congrFun he
  have ha : a.map (fun _ => ()) id = a'.map (fun _ => ()) id ∧ a.getLeft? = a'.getLeft? :=
    ⟨e (.inl .o), e (.inr ⟨true, .o⟩)⟩
  have hb : b.map (·.2) id = b'.map (·.2) id ∧
      b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) ∧
      b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) :=
    ⟨e (.inl .z), e (.inr ⟨true, .z⟩), e (.inr ⟨true, .t⟩)⟩
  have hl : ∀ l, coordinate_switch x β l = coordinate_switch x' β' l ∧
      (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
    fun l => ⟨e (.inl (.local_valuation_transfer_of_variable_family l)), e (.inr ⟨true, .local_valuation_transfer_of_variable_family l⟩)⟩
  obtain rfl : k = k' := e (.inl .t)
  clear he e
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | _ <;> rcases b' with ⟨⟨_, _⟩, _⟩ | _ <;> simp_all
  have h_loc_8422 : ∀ l, x l = x' l ∧ β l = β' l := fun l => by
    obtain ⟨h1, h2⟩ := hl l
    clear hl
    simp only [coordinate_switch] at h1
    cases hb : β l <;> cases hb' : β' l <;> simp_all
  obtain rfl : x = x' := funext fun l => (h_loc_8422 l).1
  obtain rfl : β = β' := funext fun l => (h_loc_8422 l).2
  rfl

open Classical in
theorem tensor_entry_eq_ite (a b k x β) : (finite_variable_family_2 P Z h s).T (assemble_variable_assignment P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).T a b k x else 0 :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem partial_assignment_of_assembled {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (MarkedLabel.assemble_indexed_family a' b' k' x' v)) :
    FiniteVariableFamily.partial_assignment_value (X := fun m => (factorial_mem_prime_of_log_norm_bound P h m).X) true (factorial_mem_prime_of_log_norm_bound P h true).T
      (fun p => assemble_etale_solution P Z h s a b k x y (.inr p)) = P.T a' b' k' x' :=
  (partial_assignment_value_single (i := true) (x := MarkedLabel.assemble_indexed_family a' b' k' x')
    (fun (j : Bool) l hj => by cases j; exacts [Empty.elim l, absurd rfl hj]) hy).trans rfl

theorem partial_assignment_of_none {a b k x y} (hy : ∀ v, y v = none) :
    FiniteVariableFamily.partial_assignment_value (X := fun m => (factorial_mem_prime_of_log_norm_bound P h m).X) false (factorial_mem_prime_of_log_norm_bound P h false).T
      (fun p => assemble_etale_solution P Z h s a b k x y (.inr p)) = 1 :=
  (partial_assignment_value_single (i := false) (x := fun l => Empty.elim l)
    (fun (j : Bool) l hj => by cases j; exacts [absurd rfl hj, hy l])
    fun l => Empty.elim l).trans (trivial_weight_eq_one _)

theorem transfer_coordinate_product (a b k x y) : (etale_solution_iff P Z h s).T (assemble_etale_solution P Z h s a b k x y) = (transfer_coordinates H K ⊞ Z).T a b k x *
    FiniteVariableFamily.partial_assignment_value (X := fun m => (factorial_mem_prime_of_log_norm_bound P h m).X) a.isLeft (factorial_mem_prime_of_log_norm_bound P h a.isLeft).T
      fun p => assemble_etale_solution P Z h s a b k x y (.inr p) :=
  rfl

theorem split_assignment_cases {a b k x y} (hx : (etale_solution_iff P Z h s).T (assemble_etale_solution P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧
        ∃ a' b' k' x', ∀ v, y v = some (MarkedLabel.assemble_indexed_family a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  rcases a with ⟨⟩ | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ : b = k ∧ x = H.blank := by by_contra hc; exact h1 (ite_eq_right hc)
    obtain ⟨-, x', hy, -⟩ := support_of_nonzero_block_value h2
    obtain ⟨a', b', k', x'', rfl⟩ := MarkedLabel.derivation_embedding_induction x'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x'', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl,
      fun v => (support_of_nonzero_block_value h2).1 true v fun e => Bool.noConfusion e⟩

theorem assemble_blank_assignment (a b k' k x) :
    split P Z h s (assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      assemble_etale_solution P Z h s (.inl ()) (.inl k) k H.blank fun v => some (MarkedLabel.assemble_indexed_family a b k' x v) := by
  rw [split_assemble_variable_assignment]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem false_assignment_eq_none_assignment (a b k x) :
    split P Z h s (assemble_variable_assignment P Z h s (.inr a) (.inr b) k x fun _ => false) =
      assemble_etale_solution P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_assemble_variable_assignment]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem split_assignment_cases_1 (x) (hx : (etale_solution_iff P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (assemble_variable_assignment P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, u, y, rfl⟩ := exists_split_assignment P Z h s x
  rcases split_assignment_cases P Z h s hx with
    ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [assemble_blank_assignment, funext hy]⟩
  · exact .inr ⟨a', b', k, u, by rw [false_assignment_eq_none_assignment, funext hy]⟩

theorem assembled_assignment_cases (x) (hx : (finite_variable_family_2 P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = assemble_variable_assignment P Z h s (.inr a) (.inr b) k y fun _ => false := by
  obtain ⟨a, b, k, y, β, rfl⟩ := exists_variable_assignment P Z h s x
  rw [tensor_entry_eq_ite] at hx
  split_ifs at hx with hβ
  swap; · exact absurd rfl hx
  obtain rfl : β = fun _ => a.isLeft := funext hβ
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := by by_contra hc; exact hx (ite_eq_right hc)
    exact .inl ⟨a, b, k', _, y, rfl⟩
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact .inr ⟨a, b, k, y, rfl⟩

theorem weight_split_assemble_left (a b k' k x) :
    (finite_variable_family_2 P Z h s).T (assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      (etale_solution_iff P Z h s).T
        (split P Z h s (assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [tensor_entry_eq_ite, assemble_blank_assignment, transfer_coordinate_product]
  simp [partial_assignment_of_assembled P Z h s (y := fun v => some (MarkedLabel.assemble_indexed_family a b k' x v)) fun _ => rfl, WeightedIrreducibilityBounds.add]

theorem weight_split_assemble_right (a b k x) :
    (finite_variable_family_2 P Z h s).T (assemble_variable_assignment P Z h s (.inr a) (.inr b) k x fun _ => false) =
      (etale_solution_iff P Z h s).T (split P Z h s (assemble_variable_assignment P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [tensor_entry_eq_ite, false_assignment_eq_none_assignment, transfer_coordinate_product]
  simp [partial_assignment_of_none P Z h s (y := fun _ => none) fun _ => rfl, WeightedIrreducibilityBounds.add]

theorem tensor_eq_split_tensor (x) : (finite_variable_family_2 P Z h s).T x = (etale_solution_iff P Z h s).T (split P Z h s x) := by
  by_cases hx : (finite_variable_family_2 P Z h s).T x = 0
  · by_contra eva_108
    rw [hx] at eva_108
    rcases split_assignment_cases_1 P Z h s _ (Ne.symm eva_108) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩ <;>
      obtain rfl := split_injective P Z h s e <;> simp_all [weight_split_assemble_left, weight_split_assemble_right]
  rcases assembled_assignment_cases P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  exacts [weight_split_assemble_left P Z h s a b k' k y, weight_split_assemble_right P Z h s a b k y]

theorem assignment_weight_expansion (a b k x y) : (etale_solution_iff P Z h s).norm_sum_le_homogeneous_card (assemble_etale_solution P Z h s a b k x y) =
    (transfer_coordinates H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.finite_variable_family_of_weighted_bounds h h).wt v) := by
  have : IsEmpty (factorial_mem_prime_of_log_norm_bound P h false).V := ⟨fun v => Empty.elim v⟩
  have w : ∀ m, (factorial_mem_prime_of_log_norm_bound P h m).wei_121 = 0 := fun m => by cases m <;> rfl
  refine (composite_weight_sum ..).trans ?_
  rw [w, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_empty (ι := (factorial_mem_prime_of_log_norm_bound P h false).V),
    zero_add, add_zero]
  exact congrArg (· + _) (marked_label_weight (transfer_coordinates H K ⊞ Z) h s a b k x)

theorem norm_eq_split_norm (x) (hx : (finite_variable_family_2 P Z h s).T x ≠ 0) :
    (finite_variable_family_2 P Z h s).norm_sum_le_homogeneous_card x = (etale_solution_iff P Z h s).norm_sum_le_homogeneous_card (split P Z h s x) := by
  rcases assembled_assignment_cases P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · have hP : ∑ v, (P.finite_variable_family_of_weighted_bounds h h).wt v (MarkedLabel.assemble_indexed_family a b k' y v) = P.w a + ∑ l, H.wt l (y l) :=
      (add_zero _).symm.trans (marked_label_weight P h h a b k' y)
    refine ((extended_family_value ..).trans (marked_label_weight _ h s _ _ k y)).trans ?_
    rw [assemble_blank_assignment, assignment_weight_expansion]
    simp [hP, H.weight_blank, homogeneous_span_bound_of_nullstellensatz, transfer_coordinates]
  · refine ((extended_family_value ..).trans (marked_label_weight _ h s _ _ k y)).trans ?_
    rw [false_assignment_eq_none_assignment, assignment_weight_expansion]
    simp

theorem etale_labelled_configuration : (finite_variable_family_2 P Z h s).labelled_configuration_relation (etale_solution_iff P Z h s) ∧ (etale_solution_iff P Z h s).labelled_configuration_relation (finite_variable_family_2 P Z h s) :=
  labelled_relation_of_reindex _ (split_locality P Z h s) (split_injective P Z h s) (tensor_eq_split_tensor P Z h s)
    (fun x hx => (split_assignment_cases_1 P Z h s x hx).elim (fun ⟨_, _, _, _, _, e⟩ => ⟨_, e.symm⟩)
      fun ⟨_, _, _, _, e⟩ => ⟨_, e.symm⟩) (norm_eq_split_norm P Z h s)

end WeightedIrreducibilityBounds
end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
