module

public import P.FgAdjoinAndIsTranscendenceBasis_M78752

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι J : Type}

lemma joint_weight_sum_product_indicator (S : Finset J) : ∀ {ι : Type} {a b : (ι → F) → J → F} {o : (ι → F) → F},
    (∀ j, depends_on_one_coordinate (a · j)) → (∀ j, depends_on_one_coordinate (b · j)) → depends_on_one_coordinate o →
    joint_weight_filtration (129 * #S + 1) fun x => algebraic_independent_of_adjoin_eq_top (o x = ∑ j ∈ S, a x j * b x j) := by
  induction S using Finset.induction_on with
  | empty => intro ι a b o ha hb ho; simpa using joint_weight_filtration_ternary ho ho ho fun u _ _ => u = 0
  | insert t S ht ih =>
    intro ι a b o ha hb ho
    have h := joint_weight_filtration_and (ih (a := fun y => a fun i => y (.inl i)) (b := fun y => b fun i => y (.inl i))
      (o := fun y : ι ⊕ Unit → F => y (.inr ())) (fun k => (ha k).exists_polynomial_lift_with_support _) (fun k => (hb k).exists_polynomial_lift_with_support _)
          (depends_on_one_coordinate.exists_complex_lattice_realization _))
      (coordinate_dependence_scalar_condition (K := Fin 4) (g := fun y => ![o fun i => y (.inl i), a (fun i => y (.inl i)) t,
        b (fun i => y (.inl i)) t, y (.inr ())]) (fun k => by
          fin_cases k
          exacts [ho.exists_polynomial_lift_with_support _, (ha t).exists_polynomial_lift_with_support _, (hb t).exists_polynomial_lift_with_support _, depends_on_one_coordinate.exists_complex_lattice_realization _]) fun v => algebraic_independent_of_adjoin_eq_top (v 0 = v 1 * v 2 +
              v 3))
    refine growth_le_of_power_bound (joint_weight_of_graph h (fun x _ => ∑ k ∈ S, a x k * b x k) fun x u => ?_)
      (by simp [card_insert_of_notMem ht]; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, sum_insert ht, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext fun _ => h1, by rw [h2, h1]⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
lemma exists_finite_indicator_representation (S : Finset J) : ∀ {ι : Type} {a : (ι → F) → J → F} {o o' : (ι → F) → F},
    (∀ j, depends_on_one_coordinate (a · j)) → depends_on_one_coordinate o → depends_on_one_coordinate o' → joint_weight_filtration (258 * #S + 1) fun x =>
      algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (1 ≤ #{j ∈ S | a x j = 1}) ∧ o' x = algebraic_independent_of_adjoin_eq_top (2 ≤ #{j ∈ S | a x j = 1})) := by
  induction S using Finset.induction_on with
  | empty => intro ι a o o' ha ho ho'; simpa using joint_weight_filtration_ternary ho ho' ho fun u v _ => u = 0 ∧ v = 0
  | insert t S ht ih =>
    intro ι a o o' ha ho ho'
    have h := joint_weight_filtration_and (ih (a := fun y => a fun i => y (.inl i)) (o := fun y : ι ⊕ Bool → F => y
        (.inr true))
      (o' := fun y => y (.inr false)) (fun k => (ha k).exists_polynomial_lift_with_support _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _))
      (coordinate_dependence_scalar_condition (K := Fin 5) (g := fun y => ![o fun i => y (.inl i), o' fun i => y (.inl i),
        a (fun i => y (.inl i)) t, y (.inr true), y (.inr false)]) (fun k => by
          fin_cases k
          exacts [ho.exists_polynomial_lift_with_support _, ho'.exists_polynomial_lift_with_support _, (ha t).exists_polynomial_lift_with_support _, depends_on_one_coordinate.exists_complex_lattice_realization _, depends_on_one_coordinate.exists_complex_lattice_realization _])
        fun v => algebraic_independent_of_adjoin_eq_top (v 0 = algebraic_independent_of_adjoin_eq_top (v 3 = 1 ∨ v 2 = 1) ∧ v 1 = algebraic_independent_of_adjoin_eq_top (v 4 = 1 ∨ v 3 = 1 ∧ v 2 = 1)))
    refine growth_le_of_power_bound (joint_weight_of_graph h (fun x b => algebraic_independent_of_adjoin_eq_top ((if b then 1 else 2) ≤ #{j ∈ S | a x j = 1})) fun x u
        => ?_)
      (by simp [card_insert_of_notMem ht]; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    have aeval_tower_eq_eval_map : #{j ∈ insert t S | a x j = 1} = #{j ∈ S | a x j = 1} + if a x t = 1 then 1 else 0 :=
        by
      by_cases hat : a x t = 1
      · rw [filter_insert, if_pos hat, if_pos hat, card_insert_of_notMem (by simp [ht])]
      · rw [filter_insert, if_neg hat, if_neg hat, add_zero]
    have shifted_commutator_sandwich_eq_zero : (algebraic_independent_of_adjoin_eq_top (algebraic_independent_of_adjoin_eq_top (1 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∨ a x t = 1) : F) =
        algebraic_independent_of_adjoin_eq_top (1 ≤ #{j ∈ insert t S | a x j = 1}) := by
      apply indicator_congr; rw [indicator_eq_one_iff_2, aeval_tower_eq_eval_map]; by_cases hat : a x t = 1 <;> simp only [hat, if_true,
          if_false,
        true_iff, or_true, or_false, add_zero] <;> omega
    have mul_106 : (algebraic_independent_of_adjoin_eq_top (algebraic_independent_of_adjoin_eq_top (2 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∨
        algebraic_independent_of_adjoin_eq_top (1 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∧ a x t = 1) : F) =
        algebraic_independent_of_adjoin_eq_top (2 ≤ #{j ∈ insert t S | a x j = 1}) := by
      apply indicator_congr; rw [indicator_eq_one_iff_2, indicator_eq_one_iff_2, aeval_tower_eq_eval_map]; by_cases hat : a x t = 1 <;> simp only [hat,
        if_true, if_false, and_true, and_false, or_false, add_zero, ne_eq, not_false_eq_true] <;>
            omega
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨funext fun b => by cases b <;> assumption, ?_⟩
      rw [h3, h4, h1, h2]; exact ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩
    · rintro ⟨rfl, h3, h4⟩; exact ⟨⟨rfl, rfl⟩, h3.trans shifted_commutator_sandwich_eq_zero.symm, h4.trans mul_106.symm⟩

variable [Fintype J] {P : Type} [Fintype P] [DecidableEq P]
def homogeneous_gradient_estimate (g : J → P) (A : Finset J) : Finset J := {j ∈ A | 2 ≤ #{i ∈ A | g i = g j}}
lemma gradient_estimate_mono (g : J → P) {A B} (h : A ⊆ B) : homogeneous_gradient_estimate g A ⊆ homogeneous_gradient_estimate g B := fun j hj => by
  simp only [homogeneous_gradient_estimate, mem_filter] at hj ⊢
  exact ⟨h hj.1, hj.2.trans (card_le_card (filter_subset_filter _ h))⟩
lemma card_large_collision_family_le (A : Finset J) (u : ℕ) :
    #{g : J → P | 2 * u ≤ #(homogeneous_gradient_estimate g A) + 1} ≤ 2 ^ #A * (#A ^ u * card P ^ (card J - u)) := by
  have key : ∀ B ∈ powersetCard u A, #{g : J → P | ∀ j ∈ B, ∃ r ∈ A, r ∉ B ∧ g j = g r} ≤
      #A ^ u * card P ^ (card J - u) := by
    intro B hB
    rw [mem_powersetCard] at hB
    let f : (J → P) → J → J ⊕ P := fun g j =>
      if h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r then .inl h.2.choose else .inr (g j)
    calc _ ≤ #(Fintype.piFinset fun j => if j ∈ B then A.map .inl else (univ : Finset P).map .inr)
        := by
          refine card_le_card_of_injOn f (by
            intro g hg
            have hg := (mem_filter.1 hg).2
            rw [mem_coe, Fintype.mem_piFinset]
            intro j
            by_cases hj : j ∈ B
            · have h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r := ⟨hj, hg j hj⟩
              simp only [f, dif_pos h, if_pos hj, mem_map, Function.Embedding.inl_apply,
                  Sum.inl.injEq]
              exact ⟨_, h.2.choose_spec.1, rfl⟩
            · simp [f, hj]) ?_
          intro g hg g' hg' e
          have hg := (mem_filter.1 hg).2
          have hg' := (mem_filter.1 hg').2
          have off : ∀ j ∉ B, g j = g' j := fun j hj => by simpa [f, hj] using congrFun e j
          funext j
          by_cases hj : j ∈ B
          · have h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r := ⟨hj, hg j hj⟩
            have h' : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g' j = g' r := ⟨hj, hg' j hj⟩
            have e1 := congrFun e j
            simp only [f, dif_pos h, dif_pos h', Sum.inl.injEq] at e1
            rw [h.2.choose_spec.2.2, h'.2.choose_spec.2.2, ← e1, off _ h.2.choose_spec.2.1]
          · exact off j hj
      _ = _ := by
          rw [Fintype.card_piFinset]
          rw [prod_congr rfl fun j _ => (apply_ite card _ _ _).trans (by simp : ite (j ∈ B) #(A.map
            Function.Embedding.inl) #((univ : Finset P).map Function.Embedding.inr) = ite (j ∈ B)
                #A (card P)),
            prod_ite, prod_const, prod_const]
          have h1 : filter (· ∈ B) univ = B := by ext; simp
          have h2 : filter (· ∉ B) univ = Bᶜ := by ext; simp
          rw [h1, h2, card_compl, hB.2]
  calc _ ≤ #((powersetCard u A).biUnion fun B => {g : J → P | ∀ j ∈ B, ∃ r ∈ A, r ∉ B ∧ g j = g r})
      := by
        refine card_le_card fun g hg => ?_
        have hu := (mem_filter.1 hg).2
        have hC : homogeneous_gradient_estimate g A ⊆ A := filter_subset _ _
        obtain ⟨R, h_mem_2328, h_integrable_31, h_loc_23339⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (↑(homogeneous_gradient_estimate g A))
          ((homogeneous_gradient_estimate g A).image g) (by rw [coe_image]; exact Set.surjOn_image _ _)
        have hR : 2 * #R ≤ #(homogeneous_gradient_estimate g A) := by
          rw [← card_image_of_injOn h_integrable_31, h_loc_23339]
          refine mul_card_image_le_card _ _ fun p hp => ?_
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
          have hj2 := (mem_filter.1 hj).2
          refine hj2.trans (card_le_card fun i hi => ?_)
          have hi' := mem_filter.1 hi
          refine mem_filter.2 ⟨mem_filter.2 ⟨hi'.1, ?_⟩, hi'.2⟩
          have : filter (fun k => g k = g i) A = filter (fun k => g k = g j) A := by rw [hi'.2]
          rwa [this]
        obtain ⟨B, hB, h_ne_zero_1238⟩ := exists_subset_card_eq (s := homogeneous_gradient_estimate g A \ R) (n := u) (by
          rw [card_sdiff_of_subset (by exact_mod_cast h_mem_2328)]; omega)
        refine mem_biUnion.2 ⟨B, mem_powersetCard.2 ⟨(hB.trans sdiff_subset).trans hC, h_ne_zero_1238⟩,
          mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩⟩
        have h_loc_8782 := (mem_sdiff.1 (hB hj)).1
        have : g j ∈ R.image g := h_loc_23339 ▸ mem_image_of_mem g h_loc_8782
        obtain ⟨r, hr, e⟩ := mem_image.1 this
        exact ⟨r, hC (by exact_mod_cast h_mem_2328 hr), fun h_loc_7462 => (mem_sdiff.1 (hB h_loc_7462)).2 hr, e.symm⟩
    _ ≤ ∑ B ∈ powersetCard u A, #A ^ u * card P ^ (card J - u) := card_biUnion_le.trans (sum_le_sum
        key)
    _ ≤ _ := by
        rw [sum_const, card_powersetCard, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

private lemma absorb_pow_two {m i a s : ℕ} (blo_104 : m ≤ 2 ^ i * a) (hs : s < a) :
    m.choose (s + 1) * (2 ^ (s + 1) * (s + 1) ^ (s / 4 + 1)) ^ (i + 4) * 2 ^ (s + 2) ≤
      ((256 * a) ^ (s / 4 + 1)) ^ (i + 4) := by
  have hf : (s + 1) ^ (s + 1) ≤ 3 ^ (s + 1) * (s + 1).factorial := by
    have h := Real.pow_div_factorial_le_exp (x := ((s + 1 : ℕ) : ℝ)) (by positivity) (s + 1)
    rw [div_le_iff₀ (by positivity)] at h
    have h3 : Real.exp ((s + 1 : ℕ) : ℝ) ≤ 3 ^ (s + 1) := by
      rw [← Real.exp_one_pow]; gcongr; exact Real.exp_one_lt_three.le
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have twice_const_le : (s + 1) ^ (s + 1) * m.choose (s + 1) ≤ 3 ^ (s + 1) * (2 ^ i * a) ^ (s + 1) := by
    calc _ ≤ 3 ^ (s + 1) * ((s + 1).factorial * m.choose (s + 1)) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hf
      _ ≤ _ := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left blo_104
              _))
  have hL : s + 1 ≤ (s / 4 + 1) * (i + 4) :=
    (show s + 1 ≤ (s / 4 + 1) * 4 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have han : a ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) ≤
      (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) := by
    calc _ = a ^ (s + 1) * ((s + 1) ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4) - (s + 1))) := by
          rw [← pow_add, Nat.add_sub_cancel' hL]
      _ ≤ a ^ (s + 1) * ((s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4) - (s + 1))) := by
          gcongr; omega
      _ = _ := by rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hL]
  have h_loc_9582 : 2 * (s + 1) ≤ 8 * (s / 4 + 1) := by omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 * (s + 1) + i * (s + 1) + (s + 1) * (i + 4) + (s + 2) ≤ 8 * ((s / 4 + 1) * (i + 4))
      := by
    nlinarith [Nat.mul_le_mul_right (i + 4) h_loc_9582]
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < s + 1) (s + 1))
  calc _ = (s + 1) ^ (s + 1) * m.choose (s + 1) *
        (2 ^ ((s + 1) * (i + 4)) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (s + 2)) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ 3 ^ (s + 1) * (2 ^ i * a) ^ (s + 1) *
        (2 ^ ((s + 1) * (i + 4)) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (s + 2)) :=
        Nat.mul_le_mul_right _ twice_const_le
    _ = 3 ^ (s + 1) * 2 ^ (i * (s + 1)) * 2 ^ ((s + 1) * (i + 4)) * 2 ^ (s + 2) *
        (a ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4))) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ 4 ^ (s + 1) * 2 ^ (i * (s + 1)) * 2 ^ ((s + 1) * (i + 4)) * 2 ^ (s + 2) *
        ((s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4))) := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _))))
              han
    _ = (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) *
        2 ^ (2 * (s + 1) + i * (s + 1) + (s + 1) * (i + 4) + (s + 2)) := by
        rw [show (4 : ℕ) ^ (s + 1) = 2 ^ (2 * (s + 1)) by rw [pow_mul]; norm_num]; ring
    _ ≤ (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (8 * ((s / 4 + 1) * (i + 4))) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad)
    _ = _ := by rw [← pow_mul, pow_mul 2 8, mul_pow, show (2 : ℕ) ^ 8 = 256 by norm_num]; ring

lemma exists_sparse_hash_family {i a : ℕ} (a0 : 0 < a) (blo_104 : card J ≤ 2 ^ i * a) :
    ∃ g : Fin (i + 4) → J → Fin (256 * a), ∀ A : Finset J, #A ≤ a → ∃ r, 2 * #(homogeneous_gradient_estimate (g r) A) ≤ #A :=
        by
  by_contra hno
  push_neg at hno
  have term : ∀ s < a, (card J).choose (s + 1) * (2 ^ (s + 1) * ((s + 1) ^ (s / 4 + 1) *
      (256 * a) ^ (card J - (s / 4 + 1)))) ^ (i + 4) * 2 ^ (s + 2) ≤ ((256 * a) ^ card J) ^ (i + 4)
          := by
    intro s hs
    rcases lt_or_ge (card J) (s + 1) with hm | hm
    · simp [Nat.choose_eq_zero_of_lt hm]
    have core := absorb_pow_two (s := s) blo_104 hs
    have hu : s / 4 + 1 ≤ card J := by omega
    calc _ = ((256 * a) ^ (card J - (s / 4 + 1))) ^ (i + 4) * ((card J).choose (s + 1) *
          (2 ^ (s + 1) * (s + 1) ^ (s / 4 + 1)) ^ (i + 4) * 2 ^ (s + 2)) := by
          simp only [mul_pow, ← pow_mul]; ring
      _ ≤ ((256 * a) ^ (card J - (s / 4 + 1))) ^ (i + 4) * ((256 * a) ^ (s / 4 + 1)) ^ (i + 4) :=
          Nat.mul_le_mul_left _ core
      _ = _ := by rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hu]
  have cover : (univ : Finset (Fin (i + 4) → J → Fin (256 * a))) ⊆ (range a).biUnion fun s =>
      (powersetCard (s + 1) univ).biUnion fun A =>
        Fintype.piFinset fun _ => {h : J → Fin (256 * a) | 2 * (s / 4 + 1) ≤ #(homogeneous_gradient_estimate h A) + 1} := by
    intro g _
    obtain ⟨A, hA, hr⟩ := hno g
    obtain ⟨s, hs⟩ : ∃ s, #A = s + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => by
        have := hr 0; have : #(homogeneous_gradient_estimate (g 0) A) ≤ #A := card_le_card (filter_subset _ _); omega
    exact mem_biUnion.2 ⟨s, mem_range.2
        (by omega), mem_biUnion.2 ⟨A, mem_powersetCard.2 ⟨subset_univ _, hs⟩,
      Fintype.mem_piFinset.2 fun r => mem_filter.2 ⟨mem_univ _, by have := hr r; omega⟩⟩⟩
  have hA : ∀ s, ∀ A ∈ powersetCard (s + 1) (univ : Finset J), #(Fintype.piFinset fun _ : Fin (i +
      4) =>
      {h : J → Fin (256 * a) | 2 * (s / 4 + 1) ≤ #(homogeneous_gradient_estimate h A) + 1}) ≤
      (2 ^ (s + 1) * ((s + 1) ^ (s / 4 + 1) * (256 * a) ^ (card J - (s / 4 + 1)))) ^ (i + 4) := by
    intro s A hA
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ _
    have := card_large_collision_family_le (P := Fin (256 * a)) A (s / 4 + 1)
    rwa [(mem_powersetCard.1 hA).2, Fintype.card_fin] at this
  have h2 := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun s _ =>
    card_biUnion_le.trans (sum_le_sum (hA s))))
  simp only [sum_const, card_powersetCard, card_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_fin] at h2
  set M := ((256 * a) ^ card J) ^ (i + 4) with h_loc_14898
  have h3 : (M : ℝ) ≤ ∑ s ∈ range a, (M : ℝ) / 2 ^ (s + 2) := by
    refine ((Nat.cast_le (α := ℝ)).2 h2).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun s hs => ?_
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast term s (mem_range.1 hs)
  have h4 : ∑ s ∈ range a, (M : ℝ) / 2 ^ (s + 2) = (M : ℝ) / 4 * ∑ s ∈ range a, (1 / 2 : ℝ) ^ s :=
      by
    rw [mul_sum]; refine sum_congr rfl fun s _ => ?_; rw [pow_add, one_div_pow]; ring
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (pow_pos (pow_pos (by omega) _) _)
  nlinarith [sum_geometric_two_le a]

theorem estimate_of_single_depth_weight : weighted_complex_coordinate_condition := by
  refine ⟨10 ^ 4, fun J Kv _ _ i a k blo_104 hak => ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · haveI : IsEmpty J := Fintype.card_eq_zero_iff.1 (by simpa using blo_104)
    exact ⟨Empty, inferInstance, fun _ j => isEmptyElim j, by simp, fun _ _ j => isEmptyElim j,
      joint_weight_filtration_congr joint_weight_filtration_one fun x => indicator_eq_one_of_true ⟨by simp [wt], fun p => p.elim⟩⟩
  obtain ⟨D, hD⟩ : ∃ D, D = i + 4 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin D → J → Fin (256 * a), ∀ A : Finset J, #A ≤ a → ∃ r, 2 * #(homogeneous_gradient_estimate (g r)
      A) ≤ #A := by
    subst hD; exact exists_sparse_hash_family a0 blo_104
  have padic_field_derivation : 0 < D := by omega
  set T := D * (k + 1) with hT
  have adjoint_relation_of_local_coordinates : 0 < T := Nat.mul_pos padic_field_derivation k.succ_pos
  let G : ℕ → J → Fin (256 * a) := fun t => g ⟨t % D, Nat.mod_lt _ padic_field_derivation⟩
  let A : (J → F) → ℕ → Finset J := fun S t => Nat.rec {j | S j = 1} (fun t B => homogeneous_gradient_estimate (G t) B) t
  have As : ∀ S t, A S (t + 1) = homogeneous_gradient_estimate (G t) (A S t) := fun _ _ => rfl
  have exists_preimage_of_mem_degree_zero : ∀ S j, j ∈ A S 0 ↔ S j = 1 := fun S j => by simp [A]
  have h_subset_89 : ∀ S t t', t ≤ t' → A S t' ⊆ A S t := fun S t t' h => by
    induction h with
    | refl => exact subset_rfl
    | step _ ih => rw [As]; exact (filter_subset _ _).trans ih
  have mat_110 : ∀ S, wt S ≤ a → ∀ q, 2 ^ q * #(A S (D * q)) ≤ wt S := by
    intro S hS q
    induction q with
    | zero => simp [A, wt]
    | succ q ih =>
      obtain ⟨r, hr⟩ := hg (A S (D * q)) ((Nat.le_mul_of_pos_left _ (by positivity)).trans
          (ih.trans hS))
      have e : G (D * q + r) = g r := congrArg g (Fin.ext (show (D * q + r) % D = r by
        rw [Nat.mul_comm, Nat.mul_add_mod_of_lt r.2]))
      have h1 : A S (D * (q + 1)) ⊆ homogeneous_gradient_estimate (g r) (A S (D * q)) := by
        refine (h_subset_89 S (D * q + r + 1) (D * (q + 1))
            (by have := r.2; rw [mul_add_one]; omega)).trans ?_
        rw [As, e]; exact gradient_estimate_mono _ (h_subset_89 _ _ _ (by omega))
      calc _ ≤ 2 ^ q * (2 * #(homogeneous_gradient_estimate (g r) (A S (D * q)))) := by
            rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (card_le_card h1))
        _ ≤ _ := (Nat.mul_le_mul_left _ hr).trans ih
  have auxiliary_form_bound : ∀ S, wt S ≤ a → A S T = ∅ := fun S hS => card_eq_zero.1 (by
    have h1 : 2 ^ (k + 1) * #(A S T) ≤ wt S := mat_110 S hS (k + 1)
    have h2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    by_contra h0
    have := Nat.le_mul_of_pos_right (2 ^ (k + 1)) (Nat.pos_of_ne_zero h0)
    omega)
  let τ : (J → F) → J → ℕ := fun S j => if h : ∃ t, j ∉ A S (t + 1) then Nat.find h else 0
  have h_le_4533 : ∀ S j, wt S ≤ a → S j = 1 → j ∈ A S (τ S j) ∧ j ∉ A S (τ S j + 1) ∧ τ S j < T := by
    intro S j hS hj
    have ex : ∃ t, j ∉ A S (t + 1) := ⟨T - 1, by rw [Nat.sub_add_cancel adjoint_relation_of_local_coordinates, auxiliary_form_bound S hS]; simp⟩
    simp only [τ, dif_pos ex]
    refine ⟨?_, Nat.find_spec ex, (Nat.find_min' ex (show j ∉ A S (T - 1 + 1) by
      rw [Nat.sub_add_cancel adjoint_relation_of_local_coordinates, auxiliary_form_bound S hS]; simp)).trans_lt (by omega)⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
    · rw [h, exists_preimage_of_mem_degree_zero]; exact hj
    · have := Nat.find_min ex (Nat.sub_lt h one_pos)
      rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find ex from h), not_not] at this
  have mem : ∀ S j, wt S ≤ a → ∀ t, (j ∈ A S t ↔ S j = 1 ∧ t ≤ τ S j) := by
    intro S j hS t
    by_cases hj : S j = 1
    · obtain ⟨h1, h2, -⟩ := h_le_4533 S j hS hj
      refine ⟨fun h => ⟨hj, not_lt.1 fun h' => h2 (h_subset_89 _ _ _ h' h)⟩, fun h => h_subset_89 _ _ _ h.2 h1⟩
    · exact ⟨fun h => (hj ((exists_preimage_of_mem_degree_zero S j).1 (h_subset_89 _ _ _ (Nat.zero_le t) h))).elim, fun h => (hj h.1).elim⟩
  let ν : (J → F) → J → Fin D × Fin (256 * a) := fun S j => (⟨τ S j % D, Nat.mod_lt _ padic_field_derivation⟩, G (τ S
      j) j)
  refine ⟨Fin D × Fin (256 * a), inferInstance, ν,
    by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith, fun S hS => ?_, ?_⟩
  · have key : ∀ j j', S j = 1 → S j' = 1 → τ S j ≤ τ S j' → ν S j = ν S j' → j = j' := by
      intro j j' hj hj' hle he
      obtain ⟨a1, a2, -⟩ := h_le_4533 S j hS hj
      have evr_100 := (h_le_4533 S j' hS hj').1
      simp only [ν, Prod.mk.injEq, Fin.mk.injEq] at he
      have h_loc_16674 : G (τ S j') = G (τ S j) := congrArg g (Fin.ext he.1.symm)
      by_contra eva_108
      apply a2
      rw [As, homogeneous_gradient_estimate, mem_filter]
      refine ⟨a1, (card_pair eva_108).symm.le.trans (card_le_card ?_)⟩
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨a1, rfl⟩
      · rw [mem_singleton.1 hx]
        exact mem_filter.2 ⟨h_subset_89 _ _ _ hle evr_100, (congrFun h_loc_16674 j').symm.trans he.2.symm⟩
    intro j hj j' hj' he
    rcases le_total (τ S j) (τ S j') with h | h
    exacts [key j j' hj hj' h he, (key j' j hj' hj h he.symm).symm]
  have h_loc_22774 : ∀ r : Fin D, #{t : Fin T | (t : ℕ) % D = r} ≤ k + 1 := fun r => by
    refine (card_le_card_of_injOn (fun t : Fin T => (⟨(t : ℕ) / D, Nat.div_lt_of_lt_mul t.2⟩ : Fin
        (k + 1)))
      (by intro t _; exact mem_coe.2 (mem_univ _)) ?_).trans (by simp)
    intro t ht t' ht' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Fin.mk.injEq] at ht ht' e
    have h1 := Nat.div_add_mod (t : ℕ) D
    have h2 := Nat.div_add_mod (t' : ℕ) D
    rw [e, ht.trans ht'.symm] at h1
    exact Fin.ext (by omega)
  have h_lt_806 : card J < 2 ^ (i + k + 1) := (blo_104.trans (Nat.mul_le_mul_left _ hak)).trans_lt
    (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have haw : a < 2 ^ (i + k + 1) := hak.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  let V := (J ⊕ (J ⊕ Fin D × Fin (256 * a)) × Kv) ⊕
    ((Fin (T + 1) × J) ⊕ ((Fin T × Fin (256 * a)) × Bool) ⊕ (J × Fin D))
  have C0 : joint_weight_filtration (card J * 1) fun y : V → F => algebraic_independent_of_adjoin_eq_top (∀ j, y (.inr (.inl (0, j))) = y (.inl (.inl j)))
      :=
    joint_weight_filtration_forall fun j => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (ι := V) (.inr (.inl (0, j)))) (depends_on_one_coordinate.exists_complex_lattice_realization _)
      (depends_on_one_coordinate.exists_complex_lattice_realization (ι := V) (.inr (.inl (0, j)))) fun u v _ => u = v
  have C1 : joint_weight_filtration (∑ exists_uniform_fixed_space_bounds : Fin T × Fin (256 * a), (258 * #{j | G exists_uniform_fixed_space_bounds.1 j = exists_uniform_fixed_space_bounds.2} + 1)) fun y : V → F =>
      algebraic_independent_of_adjoin_eq_top (∀ exists_uniform_fixed_space_bounds : Fin T × Fin (256 * a),
        y (.inr (.inr (.inl (exists_uniform_fixed_space_bounds, true)))) = algebraic_independent_of_adjoin_eq_top (1 ≤ #{j ∈ {j | G exists_uniform_fixed_space_bounds.1 j = exists_uniform_fixed_space_bounds.2} | y (.inr (.inl
            (exists_uniform_fixed_space_bounds.1.castSucc, j))) = 1}) ∧
        y (.inr (.inr (.inl (exists_uniform_fixed_space_bounds, false)))) = algebraic_independent_of_adjoin_eq_top (2 ≤ #{j ∈ {j | G exists_uniform_fixed_space_bounds.1 j = exists_uniform_fixed_space_bounds.2} | y (.inr (.inl
            (exists_uniform_fixed_space_bounds.1.castSucc, j))) = 1})) :=
    joint_weight_filtration_congr (joint_weight_filtration.valuation_bound_finset_prod fun exists_uniform_fixed_space_bounds => exists_finite_indicator_representation _ (a := fun (y : V → F) (j : J) => y (.inr (.inl
        (exists_uniform_fixed_space_bounds.1.castSucc, j))))
      (o := fun y : V → F => y (.inr (.inr (.inl (exists_uniform_fixed_space_bounds, true))))) (o' := fun y => y (.inr (.inr (.inl
          (exists_uniform_fixed_space_bounds, false)))))
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _)) fun _ => residual_independence_product_formula _
  have card_common_zeros_le_of_not_dvd : joint_weight_filtration (card (Fin T × J) * 1) fun y : V → F => algebraic_independent_of_adjoin_eq_top (∀ affine_row_derivative : Fin T × J, y (.inr (.inl
      (affine_row_derivative.1.succ, affine_row_derivative.2))) =
      y (.inr (.inl (affine_row_derivative.1.castSucc, affine_row_derivative.2))) * y (.inr (.inr (.inl ((affine_row_derivative.1, G affine_row_derivative.1 affine_row_derivative.2), false)))))
          :=
    joint_weight_filtration_forall fun affine_row_derivative => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) fun u v w => u = v * w
  have vanishing_of_many_curve_points_2 : joint_weight_filtration (card (J × Fin D) * (129 * (k + 1) + 1)) fun y : V → F => algebraic_independent_of_adjoin_eq_top (∀ ad_intertwine_mul_vec : J × Fin D,
      y (.inr (.inr (.inr ad_intertwine_mul_vec))) = ∑ t ∈ {t : Fin T | (t : ℕ) % D = ad_intertwine_mul_vec.2},
        y (.inr (.inl (t.castSucc, ad_intertwine_mul_vec.1))) * (1 + y (.inr (.inl (t.succ, ad_intertwine_mul_vec.1))))) :=
    joint_weight_filtration_forall fun ad_intertwine_mul_vec => growth_le_of_power_bound (joint_weight_sum_product_indicator _ (a := fun (y : V → F) (t : Fin T) => y (.inr (.inl
        (t.castSucc, ad_intertwine_mul_vec.1))))
      (b := fun (y : V → F) (t : Fin T) => 1 + y (.inr (.inl (t.succ, ad_intertwine_mul_vec.1)))) (o := fun y : V → F
          => y (.inr (.inr (.inr ad_intertwine_mul_vec))))
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => (depends_on_one_coordinate.exists_complex_lattice_realization _).map (1 + ·)) (depends_on_one_coordinate.exists_complex_lattice_realization _))
          (by have := h_loc_22774 ad_intertwine_mul_vec.2; omega)
  have exists_small_kernel_vector_3 : joint_weight_filtration (20 * (card J + 1) * (i + k + 1)) fun y : V → F => algebraic_independent_of_adjoin_eq_top (wt (fun j => y (.inl (.inl
      j))) ≤ a) :=
    joint_weight_filtration_congr (matrix_reduction_degree_bound (act := fun y : V → F => fun j => y (.inl (.inl j))) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
        h_lt_806 haw)
      fun y => by rw [reduction_eq_filter_card]; unfold wt; congr!
  have curve_point_bound_3 : joint_weight_filtration (∑ exists_integral_regular_representation : (Fin D × Fin (256 * a)) × Kv, (129 * #{j | g exists_integral_regular_representation.1.1 j = exists_integral_regular_representation.1.2} + 1)) fun y
      : V → F =>
      algebraic_independent_of_adjoin_eq_top (∀ exists_integral_regular_representation : (Fin D × Fin (256 * a)) × Kv, y (.inl (.inr (.inr exists_integral_regular_representation.1, exists_integral_regular_representation.2))) =
        ∑ j ∈ {j | g exists_integral_regular_representation.1.1 j = exists_integral_regular_representation.1.2}, y (.inr (.inr (.inr (j, exists_integral_regular_representation.1.1)))) * y (.inl (.inr (.inl
            j, exists_integral_regular_representation.2)))) :=
    joint_weight_filtration_congr (joint_weight_filtration.valuation_bound_finset_prod fun exists_integral_regular_representation => joint_weight_sum_product_indicator _ (a := fun (y : V → F) (j : J) => y (.inr (.inr (.inr (j,
        exists_integral_regular_representation.1.1)))))
      (b := fun (y : V → F) (j : J) => y (.inl (.inr (.inl j, exists_integral_regular_representation.2)))) (o := fun y : V → F => y
          (.inl (.inr (.inr exists_integral_regular_representation.1, exists_integral_regular_representation.2))))
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _)) fun _ => residual_independence_product_formula _
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and (joint_weight_filtration_and (joint_weight_filtration_and (joint_weight_filtration_and C0 C1) card_common_zeros_le_of_not_dvd) vanishing_of_many_curve_points_2) exists_small_kernel_vector_3) curve_point_bound_3)
    (fun x => Sum.elim (fun affine_row_derivative => algebraic_independent_of_adjoin_eq_top (affine_row_derivative.2 ∈ A (fun j => x (.inl j)) affine_row_derivative.1))
      (Sum.elim (fun h_arg_14134 => algebraic_independent_of_adjoin_eq_top ((if h_arg_14134.2 then 1 else 2) ≤ #{j ∈ {j | G h_arg_14134.1.1 j = h_arg_14134.1.2} |
          (algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j => x (.inl j)) h_arg_14134.1.1) : F) = 1}))
        fun ad_intertwine_mul_vec => algebraic_independent_of_adjoin_eq_top (x (.inl ad_intertwine_mul_vec.1) = 1 ∧ τ (fun j => x (.inl j)) ad_intertwine_mul_vec.1 % D = ad_intertwine_mul_vec.2))) fun x b =>
            ?_) ?_
  · have field_absolute_value : ∀ j, (algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j => x (.inl j)) 0) : F) = x (.inl j) := fun j => by
      rw [indicator_congr (exists_preimage_of_mem_degree_zero _ j), indicator_eq_one_eq_self]
    have two_mul_I_ne_zero : ∀ (t : ℕ) j, (algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j => x (.inl j)) (t + 1)) : F) = algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j => x
        (.inl j)) t) *
        algebraic_independent_of_adjoin_eq_top (2 ≤ #{i ∈ {i | G t i = G t j} | (algebraic_independent_of_adjoin_eq_top (i ∈ A (fun j => x (.inl j)) t) : F) = 1}) := fun
                t j => by
      rw [indicator_mul_indicator]; apply indicator_congr; rw [As, homogeneous_gradient_estimate, mem_filter]
      exact and_congr_right fun _ => iff_of_eq (congrArg (2 ≤ ·) (congrArg card
          (by ext i; simp [indicator_eq_one_iff_2, and_comm])))
    have modular_matrix_family : wt (fun j => x (.inl j)) ≤ a → ∀ j (r : Fin D), (algebraic_independent_of_adjoin_eq_top (x (.inl j) = 1 ∧ τ (fun j => x
        (.inl j)) j % D = r) : F) =
        ∑ t ∈ {t : Fin T | (t : ℕ) % D = r}, algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j => x (.inl j)) t) *
          (1 + algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j => x (.inl j)) (t + 1))) := fun hw j r => by
      by_cases h1 : x (.inl j) = 1
      · have hτ := (h_le_4533 _ j hw h1).2.2
        have term : ∀ t : ℕ, (algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j => x (.inl j)) t) : F) * (1 + algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j =>
            x (.inl j)) (t + 1))) =
            algebraic_independent_of_adjoin_eq_top (t = τ (fun j => x (.inl j)) j) := fun t => by
          simp only [mem _ j hw, h1, true_and]
          unfold algebraic_independent_of_adjoin_eq_top; split_ifs <;> first | decide | omega
        simp only [term]
        rw [sum_filter, sum_eq_single (⟨_, hτ⟩ : Fin T) (fun t _ ht => by
          split_ifs; exacts [indicator_eq_zero_of_not fun h => ht (Fin.ext h), rfl]) (fun h => (h (mem_univ
              _)).elim)]
        simp only [h1, true_and]; split_ifs with h <;> simp [h]
      · have : ∀ t, j ∉ A (fun j => x (.inl j)) t := fun t h => h1 ((mem _ j hw t).1 h).1
        simp [this, h1]
    have h_loc_7389 : wt (fun j => x (.inl j)) ≤ a → ∀ (p : Fin D × Fin (256 * a)) k,
        ∑ j ∈ {j | g p.1 j = p.2}, (algebraic_independent_of_adjoin_eq_top (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j % D = p.1) : F)
            * x (.inr (.inl j, k)) =
          ∑ j, algebraic_independent_of_adjoin_eq_top (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) * x (.inr (.inl j, k)) := fun
              hw p k => by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      have e : (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) ↔
          (g p.1 j = p.2 ∧ (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j % D = p.1)) := by
        obtain ⟨r, q⟩ := p
        simp only [ν, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, h3⟩; subst h2; exact ⟨h3, h1, rfl⟩
        · rintro ⟨h3, h1, h2⟩
          obtain rfl : (⟨_, Nat.mod_lt _ padic_field_derivation⟩ : Fin D) = r := Fin.ext h2
          exact ⟨h1, rfl, h3⟩
      by_cases hq : g p.1 j = p.2 <;> simp [hq, indicator_congr e]
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      have dependent_of_height_axioms : ∀ (t : Fin (T + 1)) j, b (.inl (t, j)) = algebraic_independent_of_adjoin_eq_top (j ∈ A (fun j => x (.inl j)) t) := by
        intro t
        induction t using Fin.induction with
        | zero => intro j; rw [h0 j, Fin.val_zero, field_absolute_value]
        | succ t ih =>
          intro j
          rw [h2 (t, j), ih, (h1 (t, G t j)).2]
          simp only [ih, Fin.val_succ, Fin.coe_castSucc]
          exact (two_mul_I_ne_zero t j).symm
      refine ⟨funext fun v => ?_, h4, fun p k => ?_⟩
      · rcases v with affine_row_derivative | ⟨⟨t, q⟩, _ | _⟩ | ad_intertwine_mul_vec
        · exact dependent_of_height_axioms affine_row_derivative.1 affine_row_derivative.2
        · simp only [Sum.elim_inl, Sum.elim_inr, (h1 (t, q)).2, dependent_of_height_axioms, Fin.coe_castSucc,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [Sum.elim_inl, Sum.elim_inr, (h1 (t, q)).1, dependent_of_height_axioms, Fin.coe_castSucc, ↓reduceIte]
        · simp only [Sum.elim_inl, Sum.elim_inr, h3 ad_intertwine_mul_vec, dependent_of_height_axioms, Fin.coe_castSucc, Fin.val_succ]
          exact (modular_matrix_family h4 ad_intertwine_mul_vec.1 ad_intertwine_mul_vec.2).symm
      · rw [h5 (p, k)]
        have hex : ∀ j r, b (.inr (.inr (j, r))) = algebraic_independent_of_adjoin_eq_top (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j
            % D = r) := fun j r => by
          rw [h3 (j, r)]; simp only [dependent_of_height_axioms, Fin.coe_castSucc, Fin.val_succ]; exact (modular_matrix_family h4 j r).symm
        simp only [hex]; exact h_loc_7389 h4 p k
    · rintro ⟨rfl, hw, hout⟩
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.coe_castSucc, Fin.val_succ,
          Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨⟨⟨⟨fun j => field_absolute_value j, fun exists_uniform_fixed_space_bounds => ⟨rfl, rfl⟩⟩, fun affine_row_derivative => two_mul_I_ne_zero _ _⟩, fun ad_intertwine_mul_vec => modular_matrix_family hw ad_intertwine_mul_vec.1
          ad_intertwine_mul_vec.2⟩, hw⟩,
        fun exists_integral_regular_representation => (hout exists_integral_regular_representation.1 exists_integral_regular_representation.2).trans (h_loc_7389 hw exists_integral_regular_representation.1 exists_integral_regular_representation.2).symm⟩
  · have fib : ∀ h : J → Fin (256 * a), ∑ q, #{j | h j = q} = card J := fun h => by
      rw [← card_univ]; exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
    have s0 : ∀ (c : ℕ) (h : J → Fin (256 * a)), ∑ q, (c * #{j | h j = q} + 1) = c * card J + 256 *
        a :=
      fun c h => by
          rw [sum_add_distrib, ← mul_sum, fib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one]
    have s1 : ∑ exists_uniform_fixed_space_bounds : Fin T × Fin (256 * a), (258 * #{j | G exists_uniform_fixed_space_bounds.1 j = exists_uniform_fixed_space_bounds.2} + 1) = T * (258 * card J
        + 256 * a) := by
      rw [Fintype.sum_prod_type]; simp only [s0, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
    have s2 : ∑ exists_integral_regular_representation : (Fin D × Fin (256 * a)) × Kv, (129 * #{j | g exists_integral_regular_representation.1.1 j = exists_integral_regular_representation.1.2} + 1) =
        card Kv * (D * (129 * card J + 256 * a)) := by
      rw [Fintype.sum_prod_type]; simp only [sum_const, card_univ, smul_eq_mul]
      rw [← mul_sum, Fintype.sum_prod_type]; simp only [s0, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
    have map_zeta_ratio : 1 ≤ 2 ^ i * a := Nat.one_le_iff_ne_zero.2 (by positivity)
    have ha' : a ≤ 2 ^ i * a := Nat.le_mul_of_pos_left _ (by positivity)
    rw [s1, s2]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [hT, hD]
    nlinarith [Nat.mul_le_mul_right (i * k) blo_104, Nat.mul_le_mul_right i blo_104, Nat.mul_le_mul_right k
        blo_104,
      Nat.mul_le_mul_right (card Kv * i) blo_104, Nat.mul_le_mul_right (card Kv) blo_104,
          Nat.mul_le_mul_right (i * k) ha',
      Nat.mul_le_mul_right i ha', Nat.mul_le_mul_right k ha', Nat.mul_le_mul_right (card Kv * i)
          ha',
      Nat.mul_le_mul_right (card Kv) ha', Nat.mul_le_mul_right i map_zeta_ratio, Nat.mul_le_mul_right k map_zeta_ratio]

end
end Ari_102.PolynomialEliminationData
