module
public import P.ExistsBoundedCounterexampleCondition_M98382
public import P.GrowthDualityHypotheses_M86291

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.evaluation_condition_of_lift

open Matrix MvPolynomial

abbrev polynomial_family_space (g : ℕ) (τ : Type) := Fin (g ^ 2) × Bool × τ × Bool

variable {F E τ κ : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
  (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)

def boolean_support : Finset Bool := if t₁ = t₀ then {false} else Finset.univ

def distance_sq_extrapolation_bound (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) : MvPolynomial (polynomial_family_space g τ × Fin g) F :=
  if b then
    if t = t₀ then ∑ i, C ((H e ᵥ* B s) i) * X ((j, true, t, true), i)
    else if t = t₁ then ∑ i, C ((H e' ᵥ* B s) i) * X ((j, true, t, true), i)
    else ∑ i, ∑ i', X ((j, true, t, false), i) * C (B s i i') * X ((j, true, t, true), i')
  else
    if t = t₀ then C (H e ⬝ᵥ B s *ᵥ H e')
    else ∑ i, ∑ i', X ((j, false, t, false), i) * C (B s i i') * X ((j, false, t, true), i')

def gram_form_eq_quadratic_of_sum (e e' : E) : MvPolynomial (polynomial_family_space g τ × Fin g) F :=
  ∑ j, ∑ b ∈ boolean_support t₀ t₁, (Matrix.of fun s t => distance_sq_extrapolation_bound H B t₀ t₁ j b e e' t s).det

def weighted_norm_mul_le {T : Type} [CommRing T] (x : polynomial_family_space g τ → E → T) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ)
    (p : E × E) : T :=
  if b then
    if t = t₀ then (if p.1 = e then x (j, true, t, true) p.2 else 0)
    else if t = t₁ then (if p.1 = e' then x (j, true, t, true) p.2 else 0)
    else x (j, true, t, false) p.1 * x (j, true, t, true) p.2
  else
    if t = t₀ then (if p = (e, e') then 1 else 0)
    else x (j, false, t, false) p.1 * x (j, false, t, true) p.2

theorem map_weighted_expression {T T' Mie_100 : Type} [CommRing T] [CommRing T'] [FunLike Mie_100 T T'] [RingHomClass Mie_100 T T'] (φ : Mie_100)
    (x : polynomial_family_space g τ → E → T)
    (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ) (p : E × E) :
    φ (weighted_norm_mul_le t₀ t₁ x j b e e' t p) = weighted_norm_mul_le t₀ t₁ (fun a e => φ (x a e)) j b e e' t p := by
  unfold weighted_norm_mul_le; split_ifs <;> simp

def eval2_pderiv_sum_smul_map (ε : polynomial_family_space g τ → κ) (e e' : E) : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ :=
  ∑ j, ∑ b ∈ boolean_support t₀ t₁, ∑ q : τ → E × E,
    (∏ t, weighted_norm_mul_le t₀ t₁ (fun a e => X (Sum.inl (ε a, e))) j b e e' t (q t)) * X (Sum.inr q)

def derivation_coordinate_map : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ →+* MvPolynomial (κ × E) F :=
  (MvPolynomial.map (aeval (hilbert_growth_and_card_bound B H)).toRingHom).comp (sumAlgEquiv ℤ (κ × E) (τ → E × E)).toRingHom

theorem sum_comm_pairs {R A A' Z Z' : Type} [AddCommMonoid R] [Fintype A] [Fintype A'] [Fintype Z] [Fintype Z']
    (f : A → A' → Z → Z' → R) :
    ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
  calc ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ i, ∑ a, ∑ b, ∑ i', f i i' a b :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

def specialize_option_vars (ε : polynomial_family_space g τ → κ) (v : polynomial_family_space g τ × Fin g) : MvPolynomial (κ × E) F :=
  ∑ a, C (H a v.2) * X (ε v.1, a)

theorem eval_coordinate_interpolation (ε : polynomial_family_space g τ → κ) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    aeval (specialize_option_vars H ε) (distance_sq_extrapolation_bound H B t₀ t₁ j b e e' t s) =
      ∑ p : E × E, weighted_norm_mul_le t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F)) j b e e' t p *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
  classical
  have lin : ∀ (a : polynomial_family_space g τ) (u : E), aeval (specialize_option_vars H ε) (∑ i, C ((H u ᵥ* B s) i) * X (a, i)) =
      ∑ p : E × E, (if p.1 = u then (X (ε a, p.2) : MvPolynomial (κ × E) F) else 0) *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
    dsimp only
    simp only [if_true]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, specialize_option_vars, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct_mulVec, dotProduct, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  have exists_hermitian_quadratic_potential : ∀ a a' : polynomial_family_space g τ, aeval (specialize_option_vars H ε)
      (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i')) =
      ∑ p : E × E, (X (ε a, p.1) * X (ε a', p.2) : MvPolynomial (κ × E) F) * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a a'
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, specialize_option_vars]
    have hL : ∀ i i', (∑ u, C (H u i) * X (ε a, u)) * C (B s i i') * (∑ u', C (H u' i') * X (ε a', u')) =
        ∑ u, ∑ u', (X (ε a, u) * X (ε a', u') : MvPolynomial (κ × E) F) *
          (C (H u i) * (C (B s i i') * C (H u' i'))) := by
      intro i i'; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => ?_; ring
    simp only [hL]
    rw [sum_comm_pairs]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    simp only [dotProduct, mulVec, map_sum, map_mul, Finset.mul_sum]
  unfold distance_sq_extrapolation_bound weighted_norm_mul_le
  cases b
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true, Bool.false_eq_true, if_false, aeval_C, algebraMap_eq]
      rw [Finset.sum_eq_single (e, e')]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · simp only [h₀, if_false, Bool.false_eq_true]
      exact exists_hermitian_quadratic_potential _ _
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true]; exact lin _ _
    · by_cases h₁ : t = t₁
      · subst h₁; simp only [h₀, if_true, if_false]; exact lin _ _
      · simp only [h₀, h₁, if_false, if_true]; exact exists_hermitian_quadratic_potential _ _

theorem combined_theta_values_eval (ε : polynomial_family_space g τ → κ) (e e' : E) :
    aeval (specialize_option_vars H ε) (gram_form_eq_quadratic_of_sum H B t₀ t₁ e e') = derivation_coordinate_map H B (eval2_pderiv_sum_smul_map t₀ t₁ ε e e') := by
  classical
  unfold gram_form_eq_quadratic_of_sum eval2_pderiv_sum_smul_map
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [AlgHom.map_det]
  have hM : (aeval (specialize_option_vars H ε)).mapMatrix (Matrix.of fun s t => distance_sq_extrapolation_bound H B t₀ t₁ j b e e' t s) =
      Matrix.of fun s t => ∑ p : E × E, weighted_norm_mul_le t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
        j b e e' t p * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    refine Matrix.ext fun s t => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, eval_coordinate_interpolation]
  rw [hM]
  refine (det_sum_columns (fun t p => weighted_norm_mul_le t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
    j b e e' t p) (fun s _ p => C (H p.1 ⬝ᵥ B s *ᵥ H p.2))).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_weighted_expression]
    simp [derivation_coordinate_map]
  · have wed_100 : derivation_coordinate_map (κ := κ) H B (X (Sum.inr q)) = C (hilbert_growth_and_card_bound B H q) := by simp [derivation_coordinate_map]
    rw [wed_100, hilbert_growth_and_card_bound, RingHom.map_det]
    rfl

theorem block_dot_product_formula (p : polynomial_family_space g τ × Fin g → F) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    eval p (distance_sq_extrapolation_bound H B t₀ t₁ j b e e' t s) =
      if b then
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else if t = t₁ then H e' ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else (fun i => p ((j, true, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i)))
      else
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ H e'
        else (fun i => p ((j, false, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, false, t, true), i))) := by
  unfold distance_sq_extrapolation_bound
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first
    | (simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]; done)
    | (rw [dotProduct_mulVec]; simp [dotProduct]; done)
    | simp

def signed_variable_index (b : Bool) (t : τ) : ℕ :=
  if b then (if t = t₀ then 1 else if t = t₁ then 1 else 2) else (if t = t₀ then 0 else 2)

theorem interpolation_entry_homogeneous (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    (distance_sq_extrapolation_bound H B t₀ t₁ j b e e' t s).IsHomogeneous (signed_variable_index t₀ t₁ b t) := by
  have lin : ∀ (a : polynomial_family_space g τ) (v : Fin g → F),
      (∑ i, C (v i) * X (a, i) : MvPolynomial (polynomial_family_space g τ × Fin g) F).IsHomogeneous 1 :=
    fun a v => IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C _ (v i)).mul (isHomogeneous_X F (a, i))
  have exists_hermitian_quadratic_potential : ∀ (a a' : polynomial_family_space g τ), (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i') :
      MvPolynomial (polynomial_family_space g τ × Fin g) F).IsHomogeneous 2 :=
    fun a a' => IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun i' _ => by
      simpa using ((isHomogeneous_X F (a, i)).mul (isHomogeneous_C _ (B s i i'))).mul (isHomogeneous_X F (a', i'))
  unfold distance_sq_extrapolation_bound signed_variable_index
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first | exact isHomogeneous_C _ _ | exact lin _ _ | exact exists_hermitian_quadratic_potential _ _

theorem sum_interpolation_degrees {b : Bool} (hb : b ∈ boolean_support t₀ t₁) :
    ∑ t, signed_variable_index t₀ t₁ b t = 2 * Fintype.card τ - 2 := by
  classical
  have hn : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨t₀⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
  have hc : ((Finset.univ : Finset τ).erase t₀).card = Fintype.card τ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  cases b
  · rw [Finset.sum_congr rfl fun t ht => show signed_variable_index t₀ t₁ false t = 2 by
      simp [signed_variable_index, Finset.ne_of_mem_erase ht]]
    simp only [Finset.sum_const, hc, smul_eq_mul, signed_variable_index]
    simp; omega
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [boolean_support, h] at hb
    have hm : t₁ ∈ (Finset.univ : Finset τ).erase t₀ := Finset.mem_erase.mpr ⟨h₁₀, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm]
    rw [Finset.sum_congr rfl fun t ht => show signed_variable_index t₀ t₁ true t = 2 by
      have := Finset.ne_of_mem_erase ht; have := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp [signed_variable_index, *]]
    have hn2 : 2 ≤ Fintype.card τ := by
      have := Finset.card_le_univ ({t₀, t₁} : Finset τ)
      rw [Finset.card_pair (Ne.symm h₁₀)] at this; exact this
    rw [Finset.sum_const, Finset.card_erase_of_mem hm, hc, smul_eq_mul]
    simp [signed_variable_index, h₁₀];      omega

theorem gram_minor_homogeneous (e e' : E) : (gram_form_eq_quadratic_of_sum H B t₀ t₁ e e').IsHomogeneous (2 * Fintype.card τ - 2) :=
  IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun b hb => by
    rw [← sum_interpolation_degrees t₀ t₁ hb]
    exact det_homogeneous_of_rows _ _ fun s t => interpolation_entry_homogeneous H B t₀ t₁ j b e e' t s

theorem coordinate_factor_degree_condition (ε : polynomial_family_space g τ → κ) (e e' : E) :
    ternary_polynomial_condition 1 (sumAlgEquiv ℤ (κ × E) (τ → E × E) (eval2_pderiv_sum_smul_map t₀ t₁ ε e e')) := by
  classical
  unfold eval2_pderiv_sum_smul_map
  simp only [map_sum, map_mul, map_prod, map_weighted_expression, sumAlgEquiv_X_inr, sumAlgEquiv_X_inl]
  refine ternary_polynomial_condition.pol_100 _ _ fun j _ => ternary_polynomial_condition.pol_100 _ _ fun b _ =>
    ternary_polynomial_condition.pol_100 _ _ fun q _ => ?_
  have hw : ∀ t, ternary_polynomial_condition 0 (weighted_norm_mul_le t₀ t₁ (fun a e => (X (ε a, e) :
      MvPolynomial (κ × E) (MvPolynomial (τ → E × E) ℤ))) j b e e' t (q t)) := by
    intro t; unfold weighted_norm_mul_le
    split_ifs
    all_goals first
      | exact ternary_polynomial_condition.tendsto_of_flat_valuation_transfer
      | exact ternary_polynomial_condition.exists_bounded_local_ideal_expansion 0
      | exact ternary_polynomial_condition.X _
      | simpa using (ternary_polynomial_condition.X _).mul (ternary_polynomial_condition.X _)
  have := (ternary_polynomial_condition.witt_filtration_finset_prod Finset.univ (fun _ => 0) _ fun t _ => hw t).mul
    (ternary_polynomial_condition.C (σ := κ × E) (isHomogeneous_X ℤ q))
  simpa using this

theorem gram_expansion_left {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (com_102 : ∀ e s a, H e ⬝ᵥ B s *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B s *ᵥ H a))
    (weierstrass_root_parameters : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    gram_form_eq_quadratic_of_sum H B t₀ t₁ e e' = ∑ i, C (c e i) * gram_form_eq_quadratic_of_sum H B t₀ t₁ (I₀ i) e' := by
  unfold gram_form_eq_quadratic_of_sum
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine det_linear_combination_column t₀ _ (fun i => Matrix.of fun s t => distance_sq_extrapolation_bound H B t₀ t₁ j b (I₀ i) e' t s) _
    (fun i s t ht => by simp [distance_sq_extrapolation_bound, ht]) (fun s => ?_)
  cases b
  · simp [distance_sq_extrapolation_bound, com_102 e s e', map_sum]
  · simp only [distance_sq_extrapolation_bound, Matrix.of_apply, if_true, weierstrass_root_parameters e s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem gram_expansion_right {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (com_102 : ∀ e s a, H a ⬝ᵥ B s *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B s *ᵥ H (I₀ i)))
    (weierstrass_root_parameters : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    gram_form_eq_quadratic_of_sum H B t₀ t₁ e e' = ∑ i, C (c e' i) * gram_form_eq_quadratic_of_sum H B t₀ t₁ e (I₀ i) := by
  unfold gram_form_eq_quadratic_of_sum
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  cases b
  · refine det_linear_combination_column t₀ _ (fun i => Matrix.of fun s t => distance_sq_extrapolation_bound H B t₀ t₁ j false e (I₀ i) t s) _
      (fun i s t ht => by simp [distance_sq_extrapolation_bound, ht]) (fun s => ?_)
    simp [distance_sq_extrapolation_bound, com_102 e' s e, map_sum]
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [boolean_support, h] at hb
    refine det_linear_combination_column            t₁ _ (fun i => Matrix.of fun s t => distance_sq_extrapolation_bound H B t₀ t₁ j true e (I₀ i) t s) _
      (fun i s t ht => by simp [distance_sq_extrapolation_bound, ht]) (fun s => ?_)
    simp only [distance_sq_extrapolation_bound, Matrix.of_apply, if_true, h₁₀, if_false, weierstrass_root_parameters e' s, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion.evaluation_condition_of_lift
