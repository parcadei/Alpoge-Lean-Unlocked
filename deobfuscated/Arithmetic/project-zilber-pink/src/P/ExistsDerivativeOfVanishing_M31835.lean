module

public import P.DyadicValuationEq_M62067

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
open Moc_101
variable {A B : Type} (F : Flat) {R : ℝ}

def endomorphism_base_change (Y : FiniteVariableFamily) : Moc_101 Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, wei_121 := Y.wei_121 }

def extend_valuation_transfer (e : Moc_101 A) (Y : FiniteVariableFamily) : Moc_101 A := (e.mul (endomorphism_base_change Y)).exi_108 (·, ())

theorem norm_sum_coprod (e : Moc_101 A) (Y : FiniteVariableFamily) (z) :
    (extend_valuation_transfer e Y).norm_sum_le_homogeneous_card z = e.norm_sum_le_homogeneous_card (fun l => z (.inl l)) + Y.norm_sum_le_homogeneous_card fun v => z (.inr v) := by
  simp only [extend_valuation_transfer, Moc_101.norm_sum_le_homogeneous_card, Moc_101.mul, Moc_101.exi_108, endomorphism_base_change, FiniteVariableFamily.norm_sum_le_homogeneous_card]; erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem extend_valuation_transfer_up (e : Moc_101 A) (Y : FiniteVariableFamily) (c : ℝ) : (extend_valuation_transfer e Y).up c = extend_valuation_transfer (e.up c) Y := by
  simp only [extend_valuation_transfer, Moc_101.up, Moc_101.mul, Moc_101.exi_108]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem extend_mul_right_related (e : Moc_101 A) (Y : FiniteVariableFamily) (f : Moc_101 B) :
    ((extend_valuation_transfer e Y).mul f).labelled_configuration_relation (extend_valuation_transfer (e.mul f) Y) := by
  refine labelled_configuration_relation.transfer_of_product_factorization
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [extend_valuation_transfer, Moc_101.norm_sum_le_homogeneous_card, Moc_101.mul, Moc_101.exi_108, endomorphism_base_change, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem extend_mul_left_related (f : Moc_101 B) (e : Moc_101 A) (Y : FiniteVariableFamily) :
    (f.mul (extend_valuation_transfer e Y)).labelled_configuration_relation (extend_valuation_transfer (f.mul e) Y) := by
  refine labelled_configuration_relation.transfer_of_product_factorization
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [extend_valuation_transfer, Moc_101.norm_sum_le_homogeneous_card, Moc_101.mul, Moc_101.exi_108, endomorphism_base_change, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem extend_valuation_transfer_congr {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') (Y : FiniteVariableFamily) : (extend_valuation_transfer e Y).labelled_configuration_relation (extend_valuation_transfer e' Y) :=
  (h.mul (labelled_configuration_relation.exists_root_reflection_matrix _)).exi_108 _

theorem shift_mul_matrix_relation (s : ℝ) (t : Moc_101 B) (Y : FiniteVariableFamily) (u : Moc_101 A) (k : B → A → ℚ) :
    (matrix_relation_of_modular_compatibility s (extend_valuation_transfer t Y) u k).labelled_configuration_relation ((matrix_relation_of_modular_compatibility s t u k).mul (Y.shift !₂[0, s])) := by
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun z => ?_)
    (fun z _ => le_of_eq ?_)
  · simp [matrix_relation_of_modular_compatibility, FiniteVariableFamily.mul, FiniteVariableFamily.shift, FiniteVariableFamily.reweight_variable_family, extend_valuation_transfer, Moc_101.mul, Moc_101.exi_108, endomorphism_base_change, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [matrix_relation_of_modular_compatibility, FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.mul, FiniteVariableFamily.shift, FiniteVariableFamily.reweight_variable_family, extend_valuation_transfer, Moc_101.mul, Moc_101.exi_108, endomorphism_base_change]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r => by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem transfer_kernel_eq_indicator (ω : A) (z) : (finite_family_of_curried_bounds A).T ω z = exists_bounded_eliminant_of_invariant_family (z () = ω) := rfl

theorem curried_family_norm_eq_zero (z) : (finite_family_of_curried_bounds A).norm_sum_le_homogeneous_card z = 0 := by simp [Moc_101.norm_sum_le_homogeneous_card, finite_family_of_curried_bounds]

theorem tensor_identity_apply (s : ℝ) (τ : Moc_101 A) (z) : (matrix_relation_of_modular_compatibility s τ (finite_family_of_curried_bounds A) fun β α => exists_bounded_eliminant_of_invariant_family (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  simp only [matrix_relation_of_modular_compatibility, transfer_kernel_eq_indicator, mul_assoc, sum_indicator_mul_eq]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h => by
    rw [indicator_of_not fun e => h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (indicator_of_true rfl)).trans (mul_one _))

theorem tensor_identity_compatibility (s : ℝ) (τ : Moc_101 A) :
    (τ.shift !₂[0, s]).Loc (extend_valuation_transfer (finite_family_of_curried_bounds A) (matrix_relation_of_modular_compatibility s τ (finite_family_of_curried_bounds A) fun β α => exists_bounded_eliminant_of_invariant_family (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (extend_valuation_transfer (finite_family_of_curried_bounds A) (matrix_relation_of_modular_compatibility s τ (finite_family_of_curried_bounds A) fun β α => exists_bounded_eliminant_of_invariant_family (β = α))).X l :=
    fun ω p l => match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.transfer_of_finite_expansion (P := fun _ => A × ∀ l, τ.X l) n (fun _ p => τ.T p.1 p.2) (fun ω x' => ?_)
    (K := fun x x' => exists_bounded_eliminant_of_invariant_family (x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ())) ∧
      ∀ l, x' (Sum.inr (Sum.inl l)) = x l)) ?_ (fun ω x => ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (Sum.inl ()) = ω ∧
        p = (x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) := by
      refine fun p => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ => ?_⟩
      subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩
      exacts [h, rfl, rfl]
    rw [Fintype.sum_eq_single ((x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) :
      A × ∀ l, τ.X l) fun p hp => by rw [indicator_of_not fun h => hp ((hn p).1 h).2, zero_mul]]
    simp only [hn]
    exact congrArg₂ (· * ·) (congrArg exists_bounded_eliminant_of_invariant_family (propext (and_iff_left rfl))).symm
      (tensor_identity_apply s τ fun v => x' (Sum.inr v))
  · refine block_kernel_compatible_forall (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (X' := (extend_valuation_transfer (finite_family_of_curried_bounds A) (matrix_relation_of_modular_compatibility s τ (finite_family_of_curried_bounds A) fun β α => exists_bounded_eliminant_of_invariant_family (β = α))).X)
      (fun j x x' => match j with
        | none => x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ()))
        | some l => x' (Sum.inr (Sum.inl l)) = x l)
      (fun j => ?_) (fun x x' => ?_)
    · rcases j with _ | l <;> intro x₁ x₂ x₁' x₂' h h'
      · simp only [h' (Sum.inl ()) rfl, h' (Sum.inr (Sum.inr ())) rfl]
      · simp only [h' (Sum.inr (Sum.inl l)) rfl, h l rfl]
    · simp [Option.forall]
  · erw [Fintype.sum_eq_single (ω, x) fun p hp => ?_]
    · show τ.T ω x = exists_bounded_eliminant_of_invariant_family (ω = ω ∧ ∀ l, x l = x l) * τ.T ω x
      rw [indicator_of_true (show ω = ω ∧ ∀ l, x l = x l from ⟨rfl, fun _ => rfl⟩), one_mul]
    · exact mul_eq_zero_of_left (indicator_of_not fun h => hp (Prod.ext h.1.symm (funext h.2))) _
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain ⟨rfl, h⟩ : ω = p1 ∧ ∀ l, p2 l = x l := indicator_ne_zero_iff.1 hK
    obtain rfl := funext h
    refine le_of_eq ?_
    rw [norm_sum_coprod]
    simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card, matrix_relation_of_modular_compatibility, Moc_101.norm_sum_le_homogeneous_card, Moc_101.shift, finite_family_of_curried_bounds]; erw [Fintype.sum_sum_type]
    simp [n]; rfl

theorem trace_bound_shift_mul (s s' : ℝ) (t u : Moc_101 A) :
    (exi_114 (s + s') t u).labelled_configuration_relation ((exi_114 s (finite_family_of_curried_bounds A) u).mul ((exi_114 s' t (finite_family_of_curried_bounds A)).shift !₂[0, s])) := by
  have hl : (matrix_relation_of_modular_compatibility (s + s') t u fun β α => exists_bounded_eliminant_of_invariant_family (β = α)) =
      matrix_relation_of_modular_compatibility s (t.shift !₂[0, s']) u fun β α => exists_bounded_eliminant_of_invariant_family (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp only [matrix_relation_of_modular_compatibility, Moc_101.shift, this, add_assoc]; rfl
  have h := (((pair_step_of_loc (tensor_identity_compatibility s' t) (Loc.exists_root_reflection_matrix u) fun β α => exists_bounded_eliminant_of_invariant_family (β = α)).prime_degree_bounds_map_cast_int_matrix).trans
    (shift_mul_matrix_relation s (finite_family_of_curried_bounds A) _ u _)).up (-((s + s') * Real.log (Fintype.card A)))
  rw [← hl] at h
  rw [dyadic_valuation_eq, dyadic_valuation_eq, dyadic_valuation_eq]
  convert h using 1
  simp only [FiniteVariableFamily.mul, FiniteVariableFamily.up, FiniteVariableFamily.shift, FiniteVariableFamily.reweight_variable_family]; congr 1; ring

theorem exists_derivative_of_vanishing (τ : Moc_101 A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : FiniteVariableFamily, Y.T ≠ 0 ∧ Y.is_analytic_over_of_involution_preserving F = τ.local_exponent_sum_sub_correction F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.labelled_configuration_relation (extend_valuation_transfer (finite_family_of_curried_bounds A) Y) := by
  have h0 : (!₂[0, 0] : double_block_equiv) = 0 := by ext i; fin_cases i <;> simp
  by_cases hT : (matrix_relation_of_modular_compatibility 0 τ (finite_family_of_curried_bounds A) fun β α => exists_bounded_eliminant_of_invariant_family (β = α)).T = 0
  · have h_loc_24018 : ∀ ω x, τ.T ω x = 0 := fun ω x => by
      simpa [tensor_identity_apply] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover Unit τ.d).up (τ.local_exponent_sum_sub_correction F), ?_, ?_, hτ,
      Loc.prime_degree_bounds_map_cast_int_matrix ?_ fun l => .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ => (); simp [FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, FiniteVariableFamily.up] at this
      exact one_ne_zero this
    · rw [FiniteVariableFamily.linear_forms_up, FiniteVariableFamily.support_integral_log_card]; simp
    · exact ⟨_, constant_mem_block_submonoid 0, fun ω x => by simp [h_loc_24018], fun _ _ _ _ h => absurd rfl h⟩
  · refine ⟨_, hT, by simp [Moc_101.local_exponent_sum_sub_correction, dyadic_valuation_eq, FiniteVariableFamily.linear_forms_up], ?_, ?_⟩
    · rintro (l | ⟨⟩)
      · simpa [matrix_relation_of_modular_compatibility, h0] using hτ l
      · show ‖(0 : double_block_equiv)‖ ≤ R; simpa using hR
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [Moc_101.shift, h0]
      exact (hs ▸ tensor_identity_compatibility 0 τ).prime_degree_bounds_map_cast_int_matrix fun  l =>
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end Ari_102.FiniteConfigurations.FiniteMatrixConfigurations
