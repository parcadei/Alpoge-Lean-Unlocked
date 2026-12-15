module

public import P.FgAdjoinAndIsTranscendenceBasis_M89947

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1

section tot
variable (a : FiniteVariableFamily) {M : Type} [Fintype M] (v₀ : a.V)

theorem extended_family_value {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → double_block_equiv) (z) :
    (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card fun v => z (.inl v) := by
  have : (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.wei_121 :=
    congrArg (· + a.wei_121) (Fintype.sum_sum_type _)
  simpa [FiniteVariableFamily.norm_sum_le_homogeneous_card] using this

theorem weight_reweight_variable (g : a.X v₀ → ℝ) (x) : (a.reweight_variable v₀ g).norm_sum_le_homogeneous_card x = a.norm_sum_le_homogeneous_card x + g (x v₀) := by
  have : (a.reweight_variable v₀ g).norm_sum_le_homogeneous_card x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.wei_121 := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, FiniteVariableFamily.norm_sum_le_homogeneous_card]
  ring

theorem composite_weight_sum (c : a.X v₀ → M) (Y : M → FiniteVariableFamily) (z) : (a.substitute_variable_family v₀ c Y).norm_sum_le_homogeneous_card z =
    a.norm_sum_le_homogeneous_card (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).wei_121 +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.substitute_variable_family v₀ c Y).norm_sum_le_homogeneous_card z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).wei_121 else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.wei_121 := by
    refine (congrArg (· + a.wei_121) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, FiniteVariableFamily.norm_sum_le_homogeneous_card]
  ring
end tot

def triv : FiniteVariableFamily := FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (V := Empty) Unit Empty.elim

theorem trivial_weight_eq_one (x) : triv.T x = 1 := by simp [triv, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]

theorem trivial_parameter_ne_zero : triv.T ≠ 0 := fun h => one_ne_zero ((trivial_weight_eq_one fun u : Empty => u.elim).symm.trans (congrFun h _))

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

def assemble_variable_assignment (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (finite_variable_family_2 P Z h s).X v := Sum.rec (MarkedLabel.assemble_indexed_family a b k x) β

def assemble_etale_solution (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.finite_variable_family_of_weighted_bounds h h).X v)) :
    ∀ v, (etale_solution_iff P Z h s).X v :=
  Sum.rec (MarkedLabel.assemble_indexed_family a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem exists_variable_assignment (x : ∀ v, (finite_variable_family_2 P Z h s).X v) : ∃ a b k y β, x = assemble_variable_assignment P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.local_valuation_transfer_of_variable_family l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem exists_split_assignment (x : ∀ v, (etale_solution_iff P Z h s).X v) : ∃ a b k x' y, x = assemble_etale_solution P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.local_valuation_transfer_of_variable_family l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def partial_variable_assignment (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.finite_variable_family_of_weighted_bounds h h).X v) :=
  MarkedLabel.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def coordinate_switch (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (finite_variable_family_2 P Z h s).X v) : ∀ v, (etale_solution_iff P Z h s).X v :=
  assemble_etale_solution P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (coordinate_switch (fun l => x (.inl (.local_valuation_transfer_of_variable_family l))) fun l => x (.inr l))
    (partial_variable_assignment P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.local_valuation_transfer_of_variable_family l))) fun l => x (.inr l))

theorem split_assemble_variable_assignment (a b k x β) : split P Z h s (assemble_variable_assignment P Z h s a b k x β) =
    assemble_etale_solution P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (coordinate_switch x β) (partial_variable_assignment P Z h a b x β) := rfl

theorem split_locality : Loc (finite_variable_family_2 P Z h s) (etale_solution_iff P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.local_valuation_transfer_of_variable_family l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.local_valuation_transfer_of_variable_family l)) rfl)

theorem split_injective : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_variable_assignment P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := exists_variable_assignment P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have evr_100 : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have blm_100 : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have def_100 : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have shifted_commutator_sandwich_eq_zero : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.local_valuation_transfer_of_variable_family l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .local_valuation_transfer_of_variable_family l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [shifted_commutator_sandwich_eq_zero]

open Classical in
theorem tensor_entry_eq_ite (a b k x β) : (finite_variable_family_2 P Z h s).T (assemble_variable_assignment P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem partial_assignment_of_assembled {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (MarkedLabel.assemble_indexed_family a' b' k' x' v)) :
    FiniteVariableFamily.partial_assignment_value (X := fun m => (factorial_mem_prime_of_log_norm_bound P h m).X) true (factorial_mem_prime_of_log_norm_bound P h true).T (fun p => assemble_etale_solution P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  partial_assignment_value_single (X := fun m => (factorial_mem_prime_of_log_norm_bound P h m).X) (i := true) (x := MarkedLabel.assemble_indexed_family a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem partial_assignment_of_none {a b k x y} (hy : ∀ v, y v = none) :
    FiniteVariableFamily.partial_assignment_value (X := fun m => (factorial_mem_prime_of_log_norm_bound P h m).X) false (factorial_mem_prime_of_log_norm_bound P h false).T (fun p => assemble_etale_solution P Z h s a b k x y (.inr p)) = 1 :=
  (partial_assignment_value_single (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (trivial_weight_eq_one _)

theorem transfer_coordinate_product (a b k x y) : (etale_solution_iff P Z h s).T (assemble_etale_solution P Z h s a b k x y) = (transfer_coordinates H K ⊞ Z).T a b k x *
    FiniteVariableFamily.partial_assignment_value (X := fun m => (factorial_mem_prime_of_log_norm_bound P h m).X) a.isLeft (factorial_mem_prime_of_log_norm_bound P h a.isLeft).T fun p => assemble_etale_solution P Z h s a b k x y (.inr p) :=
  rfl

theorem split_assignment_cases {a b k x y} (hx : (etale_solution_iff P Z h s).T (assemble_etale_solution P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (MarkedLabel.assemble_indexed_family a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [transfer_coordinate_product] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := support_of_nonzero_block_value (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := MarkedLabel.derivation_embedding_induction y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem assemble_blank_assignment (a b k' k x) : split P Z h s (assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    assemble_etale_solution P Z h s (.inl ()) (.inl k) k H.blank fun v => some (MarkedLabel.assemble_indexed_family a b k' x v) := by
  rw [split_assemble_variable_assignment]
  congr 1
  funext v
  cases v <;> rfl

theorem false_assignment_eq_none_assignment (a b k x) : split P Z h s (assemble_variable_assignment P Z h s (.inr a) (.inr b) k x fun _ => false) =
    assemble_etale_solution P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_assemble_variable_assignment]
  congr 1
  funext v
  cases v <;> rfl

theorem split_assignment_cases_1 (x) (hx : (etale_solution_iff P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (assemble_variable_assignment P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := exists_split_assignment P Z h s x
  rcases split_assignment_cases P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [assemble_blank_assignment, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [false_assignment_eq_none_assignment, funext hy]⟩

theorem assembled_assignment_cases (x) (hx : (finite_variable_family_2 P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = assemble_variable_assignment P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_variable_assignment P Z h s x
  rw [tensor_entry_eq_ite] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem weight_split_assemble_left (a b k' k x) : (finite_variable_family_2 P Z h s).T (assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (etale_solution_iff P Z h s).T (split P Z h s (assemble_variable_assignment P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [assemble_blank_assignment, transfer_coordinate_product, tensor_entry_eq_ite]
  exact Eq.trans (by simp) (congrArg _ (partial_assignment_of_assembled P Z h s fun _ => rfl).symm)

theorem weight_split_assemble_right (a b k x) : (finite_variable_family_2 P Z h s).T (assemble_variable_assignment P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (etale_solution_iff P Z h s).T (split P Z h s (assemble_variable_assignment P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [false_assignment_eq_none_assignment, transfer_coordinate_product, tensor_entry_eq_ite]
  exact Eq.trans (by simp) (congrArg _ (partial_assignment_of_none P Z h s fun _ => rfl).symm)

theorem tensor_eq_split_tensor (x) : (finite_variable_family_2 P Z h s).T x = (etale_solution_iff P Z h s).T (split P Z h s x) := by
  by_cases h1 : (finite_variable_family_2 P Z h s).T x = 0
  · by_contra eva_108
    rcases split_assignment_cases_1 P Z h s _ fun h2 => eva_108 (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact eva_108 (split_injective P Z h s e ▸ weight_split_assemble_left P Z h s a b k' k y)
    · exact eva_108 (split_injective P Z h s e ▸ weight_split_assemble_right P Z h s a b k y)
  · rcases assembled_assignment_cases P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [weight_split_assemble_left P Z h s a b k' k y, weight_split_assemble_right P Z h s a b k y]

theorem assignment_weight_expansion (a b k x y) : (etale_solution_iff P Z h s).norm_sum_le_homogeneous_card (assemble_etale_solution P Z h s a b k x y) =
    (transfer_coordinates H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.finite_variable_family_of_weighted_bounds h h).wt v) := by
  have h0 : ∀ m, (factorial_mem_prime_of_log_norm_bound P h m).wei_121 = 0 := by rintro (_ | _) <;> rfl
  refine (composite_weight_sum _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← marked_label_weight (transfer_coordinates H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem norm_eq_split_norm (x) (hx : (finite_variable_family_2 P Z h s).T x ≠ 0) : (finite_variable_family_2 P Z h s).norm_sum_le_homogeneous_card x = (etale_solution_iff P Z h s).norm_sum_le_homogeneous_card (split P Z h s x) := by
  refine (extended_family_value _ _ _ _ _).trans ?_
  rcases assembled_assignment_cases P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [assemble_blank_assignment, assignment_weight_expansion]
    refine (marked_label_weight (P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z) h s _ _ _ _).trans ?_
    have := marked_label_weight P h h a b k' y
    simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card, add_zero] at this
    simp [H.weight_blank, this]
  · rw [false_assignment_eq_none_assignment, assignment_weight_expansion]
    refine (marked_label_weight (P.homogeneous_span_bound_of_nullstellensatz K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem etale_labelled_configuration : (finite_variable_family_2 P Z h s).labelled_configuration_relation (etale_solution_iff P Z h s) ∧ (etale_solution_iff P Z h s).labelled_configuration_relation (finite_variable_family_2 P Z h s) :=
  labelled_relation_of_reindex (split P Z h s) (split_locality P Z h s) (split_injective P Z h s) (tensor_eq_split_tensor P Z h s)
    (fun x hx => by rcases split_assignment_cases_1 P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (norm_eq_split_norm P Z h s)

end WeightedIrreducibilityBounds
end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
