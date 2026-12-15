import P.SublatticeShiftAndTailConditions_M88220

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open MvPolynomial w_arith.V.EffectiveForm_1

namespace absolute_value_lift_3

def scaled_span_pow_mul_mem (g : ℕ) : ℕ := (4 * g + 1) ^ 2

theorem scaled_span_step_monotone : Monotone scaled_span_pow_mul_mem := fun _ _ h => Nat.pow_le_pow_left (by omega) 2

theorem le_scaled_span (g : ℕ) : g ≤ scaled_span_pow_mul_mem g := by
  unfold scaled_span_pow_mul_mem
  nlinarith

theorem scaled_span_le_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : scaled_span_pow_mul_mem b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold scaled_span_pow_mul_mem
  rcases Nat.lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · calc (4 * b + 1) ^ 2 ≤ ((b + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = (b + 2) ^ 4 := by ring
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_scaled_span_le_jump {G : ℕ → ℕ} (hG : Num_100 G) {k g : ℕ} (hk : k ≤ g) :
    scaled_span_pow_mul_mem^[k] g ≤ jump_1 G g := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => le_trans (le_scaled_span b) (scaled_span_le_of_prime_power_window hG b)
  have h_loc_21002 : k ≤ G^[99] g := le_trans hk (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 99 g)
  calc scaled_span_pow_mul_mem^[k] g ≤ G^[k] g := Monotone.iterate_le_of_le scaled_span_step_monotone (scaled_span_le_of_prime_power_window hG) k g
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family h_loc_21002 g
    _ = jump_1 G g := rfl

theorem prod_fin_succ_eq_prod_cons {M : Type} [CommMonoid M] {d k : ℕ} (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm]

theorem exists_bounded_representative_of_iteration (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) (roots : PolynomialNorms.aeval_eq_prod_specializations) (k : ℕ) :
    ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ),
        d + k ≤ g → Bounded_1 g H →
      ∃ R : MvPolynomial τ ℤ, Bounded_1 (scaled_span_pow_mul_mem^[k] g) R ∧ ∀ (A : Type) [CommRing A]
          (z : Fin d → A) (y : τ → A),
        y ∘ u = PolynomialNorms.exists_sum_mul_of_mem_gen z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H := by
  induction k with
  | zero =>
    intro g d τ u H _ hH
    refine ⟨rename (Sum.elim Fin.elim0 id) H,
        (exists_bihomogeneous_coordinates (Fin 0 ⊕ τ) τ g g H H).2.2.2.2.2.2.2.2.2.1 hH _, ?_⟩
    intro A _ z y _
    rw [Fintype.prod_unique, aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    intro g d τ u H hdk hH
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    obtain ⟨R₁, hR₁, hv₁⟩ := roots g d (Fin k ⊕ τ) (Sum.inr ∘ u) (rename ρ H)
      ((exists_bihomogeneous_coordinates (Fin (k + 1) ⊕ τ) (Option (Fin k ⊕ τ)) g g H H).2.2.2.2.2.2.2.2.2.1 hH ρ)
    have hR₁' : Bounded_1 (scaled_span_pow_mul_mem g) R₁ :=
      (exists_bihomogeneous_coordinates (Fin k ⊕ τ) (Fin k ⊕ τ) _ _ R₁ R₁).1 (Nat.pow_le_pow_left (by omega) 2) hR₁
    obtain ⟨R, hR, wed_100⟩ := ih (scaled_span_pow_mul_mem g) d τ u R₁ (by have := le_scaled_span g; omega) hR₁'
    refine ⟨R, hR, ?_⟩
    intro A _ z y hy
    rw [wed_100 A z y hy, prod_fin_succ_eq_prod_cons]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hv₁ A z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

end absolute_value_lift_3

theorem absolute_value_lift_1 : PolynomialNorms.absolute_value_lift_3 := by
  intro exists_bihomogeneous_coordinates roots G G' blo_104 g d k τ u H hdk hH
  obtain ⟨R, hR, wed_100⟩ := absolute_value_lift_3.exists_bounded_representative_of_iteration exists_bihomogeneous_coordinates roots k g d τ u H hdk hH
  refine ⟨R, (exists_bihomogeneous_coordinates τ τ _ _ R R).1 ?_ hR, wed_100⟩
  calc absolute_value_lift_3.scaled_span_pow_mul_mem^[k] g ≤ jump_1 G g :=
        absolute_value_lift_3.iterate_scaled_span_le_jump blo_104.1 (by omega)
    _ ≤ G' g := blo_104.2 g

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms
