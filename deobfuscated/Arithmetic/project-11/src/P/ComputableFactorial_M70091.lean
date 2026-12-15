import P.ArithmeticBoundOfMatrixEstimates_M07678
import P.ComputableConstNat_M19983
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
section Calculus
variable {α : Type} [Primcodable α]

theorem computable_nat_sub {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_nat_div {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem factorial_eq_natural_recursion (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem computable_factorial_3 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (coeff_mul_sub_extremes_mem (add_residue_representatives (Computable.fst.comp Computable.snd) (computable_const_nat 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (factorial_eq_natural_recursion (f a)).symm

theorem sum_range_eq_rec (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computable_sum_range_2 {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (add_residue_representatives (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (sum_range_eq_rec (F a) (m a)).symm

theorem computable_ternary_comp {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem computable_four_argument_comp {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem computable_five_parameter_bound_1 {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end Calculus

variable {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 h_arg_10713 : ℕ → ℕ}

theorem computable_transform_comp {α : Type} [Primcodable α]
    (h_le_1613 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_14683 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => kappa37_1 complex_transform_condition C₃ h_arg_1109 (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      complex_transform_condition ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        complex_transform_condition ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computable_five_parameter_bound_1 h_le_1613
        (computable_nat_div (computable_factorial_3 (hn.comp Computable.fst))
          (coeff_mul_sub_extremes_mem (computable_factorial_3 Computable.snd)
            (computable_factorial_3 (computable_nat_sub (hn.comp Computable.fst) Computable.snd))))
        (cartier_operator_pow_sub_pow (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computable_nat_sub (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives (add_residue_representatives (hn.comp Computable.fst) (hR.comp
            Computable.fst))
          (computable_const_nat 1))) (add_residue_representatives (hs.comp Computable.fst) (computable_const_nat 1))) (computable_const_nat 1))
        (hu.comp Computable.fst)
    refine (computable_sum_range_2 (F := fun a k => complex_transform_condition ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold kappa37_1
  exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives (add_residue_representatives (computable_ternary_comp h₃ hn hR hd) (computable_ternary_comp h_arg_14683 hn hR hd))
    (computable_const_nat 1)) (cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives hn hR) (computable_const_nat 2)) (computable_const_nat 2))) (add_residue_representatives hd (computable_const_nat 1)))
    (add_residue_representatives (computable_factorial_3 hn) (computable_const_nat 1))) (add_residue_representatives hs (computable_const_nat 1))) (add_residue_representatives (computable_const_nat 1) hsum)

theorem computable_of_computable_components {α : Type} [Primcodable α]
    (h_le_1613 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_14683 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_arg_2957 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_arg_6677 : Computable h_arg_10363)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 (n a) (R a) (d a) (t a) := by
  unfold combined_effective_bound kappa38_1
  have hG := computable_transform_comp h_le_1613 h₃ h_arg_14683 hn hR hd
    (computable_nat_sub (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow hn (computable_const_nat 2)) (add_residue_representatives ht (computable_const_nat 1))) (computable_const_nat 1))
    (computable_nat_sub (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (cartier_operator_pow_sub_pow hR hn)) (cartier_operator_pow_sub_pow hn (computable_const_nat 2)))
      (add_residue_representatives (add_residue_representatives hn hR) (computable_const_nat 1))) (add_residue_representatives ht (computable_const_nat 1))) (computable_const_nat 1))
  exact add_residue_representatives
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) (cartier_operator_pow_sub_pow hn (computable_const_nat 2))) (add_residue_representatives ht (computable_const_nat 1)))
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives (add_residue_representatives (add_residue_representatives (computable_ternary_comp h₃ hn hR hd) (computable_ternary_comp h₇ hn hR hd))
        (h_arg_6677.comp hd)) (computable_const_nat 1)) (add_residue_representatives (computable_ternary_comp h_arg_2957 hn hR hd) (computable_const_nat 1)))
        (add_residue_representatives (add_residue_representatives hn hR) (computable_const_nat 1))) (add_residue_representatives hd (computable_const_nat 1))) (add_residue_representatives (cartier_operator_pow_sub_pow hR hn) (computable_const_nat 1))))
      (add_residue_representatives hG (computable_const_nat 1)))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (computable_const_nat 4) hn) hn) (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (computable_ternary_comp h_arg_2957 hn hR hd)) hn)
        (computable_const_nat 1)))

theorem computable_transform_aux {α : Type} [Primcodable α]
    (h_le_1613 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_14683 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_arg_2957 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_arg_6677 : Computable h_arg_10363)
    (h_arg_12783 : Computable h_arg_10713) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => aggregate_estimate complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 h_arg_10713 (n a) (R a) (d a) (t a) := by
  unfold aggregate_estimate add_le_pow_add_succ
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      computable_of_computable_components h_le_1613 h₃ h_arg_14683 h₇ h_arg_2957 h_arg_6677 (hn.comp Computable.fst)
        (coeff_mul_sub_extremes_mem (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact computable_sum_range_2 (F := fun a e => combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 (n a) (R a * e) e (t a))
      (add_residue_representatives (computable_factorial_3 hd) (computable_const_nat 1)) hF
  exact add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_factorial_3 hd) (add_residue_representatives (h_arg_12783.comp hd) (computable_const_nat 1))) hsum)
    (computable_factorial_3 hd)) (computable_const_nat 1)

theorem computable_transform_family
    (h_arg_918 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_6314 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    (h_loc_2858 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_arg_2838 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_arg_7516 : Computable h_arg_10363)
    (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_bound_of_complex_transform_spec) (h_arg_12345 : effective_subspace_bound_of_height_bounds) (h₁ :
        exists_adelic_basis_of_local_frames) (h₃ : uniform_absolute_bound_condition C₃)
    (h₄ : uniform_height_estimate_1 h_arg_1109) (hCB : absolute_value_condition_8) (h_loc_17611 : archimedean_bound_hypothesis) (h_loc_16229 :
        absolute_value_bound_condition_7)
    (h_le_6042 : absolute_value_extension_condition_3) (h₇ : uniform_ternary_bound_spec C₇) (h_loc_1282 : linear_forms_subspace_bound) (hN :
        local_absolute_value_condition_1) (hS : uniform_height_bound_1 Cₛ)
    (hP : admissible_height_bound h_arg_10363) : effective_subspace_condition :=
  ⟨fun p => combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_of_computable_components h_arg_918 c₃ h_arg_6314 h_loc_2858 h_arg_2838 h_arg_7516 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    arithmetic_bound_of_matrix_estimates hH h_le_527 h_arg_12345 h₁ h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042 h₇ h_loc_1282 hN hS hP⟩

theorem computable_transform_bound
    (h_arg_918 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_6314 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    (h_loc_2858 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_arg_2838 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_arg_7516 : Computable h_arg_10363)
    (h_arg_3109 : Computable h_arg_10713)
    (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_bound_of_complex_transform_spec) (h_arg_12345 : effective_subspace_bound_of_height_bounds) (h₁ :
        exists_adelic_basis_of_local_frames) (h₃ : uniform_absolute_bound_condition C₃)
    (h₄ : uniform_height_estimate_1 h_arg_1109) (hCB : absolute_value_condition_8) (h_loc_17611 : archimedean_bound_hypothesis) (h_loc_16229 :
        absolute_value_bound_condition_7)
    (h_le_6042 : absolute_value_extension_condition_3) (h₇ : uniform_ternary_bound_spec C₇) (h_loc_1282 : linear_forms_subspace_bound) (hN :
        local_absolute_value_condition_1) (hS : uniform_height_bound_1 Cₛ)
    (hP : admissible_height_bound h_arg_10363) (hQ : absolute_value_condition_81) (hG : galois_overfield_discriminant_bound h_arg_10713) (hB :
        affine_height_map_embedding)
    (hGH : affine_height_map_automorphism) (hT : number_field_place_bound_1) : exists_computable_subspace_bound :=
  ⟨fun p => aggregate_estimate complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 h_arg_10713 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_transform_aux h_arg_918 c₃ h_arg_6314 h_loc_2858 h_arg_2838 h_arg_7516 h_arg_3109 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    combined_finite_set_bound hH h_le_527 h_arg_12345 h₁ h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042 h₇ h_loc_1282 hN hS hP hQ hG hB hGH hT⟩

end ExplicitBounds_1.EffectiveSubspace_1
