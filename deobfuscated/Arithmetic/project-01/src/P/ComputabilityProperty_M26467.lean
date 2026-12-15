import P.NumberFieldHeightImplication_M90026
import P.ExistsOrbitHeightGt_M71849

namespace NumberFieldEmbeddings_1

open NumberFieldPolynomials_2

def galois_degree_bound_1 (e C : ℕ → ℕ → ℕ) (g k N d : ℕ) : ℕ :=
  (computation_limit e C g N (polynomial_complexity_bound_10 g k N d) + 1) * polynomial_complexity_bound_10 g k N d

def computable_bound_condition_3 : Prop :=
  (∀ e C, (degree_coefficient_bounds e C → ∀ g k N n, uniform_curve_bound g N →
      integer_predicate_bound g k N n (iterated_family_bound e C g k N n) (·.natAbs ≤ n)) ∧ (Computable e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => iterated_family_bound e C x.1.1 x.1.2 x.2.1 x.2.2)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ g k N d, uniform_curve_bound g N → (∀ t ≤ polynomial_complexity_bound_10 g k N d, degree_bound_condition_3 t (e t) (C t)) →
      integer_predicate_bound g k N d (galois_degree_bound_1 e C g k N d) fun _ => True) ∧ (Computable₂ e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => galois_degree_bound_1 e C x.1.1 x.1.2 x.2.1 x.2.2)

attribute [local irreducible] Computable in
theorem computability_property_3 : computable_bound_condition_3 := by
  refine ⟨fun e C => ⟨fun h _ k _ n level => galois_discriminant_bound h level k n, fun he hC =>
    computable_galois_degree_bound he hC (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩, fun e C =>
    ⟨fun g k N d level h => number_field_height_implication level fun _ _ L _ _ _ _ o η deg _ field_condition_of_adjoint_spectrum _ =>
      ((computable_number_field_bound_6 e C).1 g N _ level.1 level.2.1).1 (.trans (by decide) level.2.2) h L o η deg trivial field_condition_of_adjoint_spectrum,
      fun he hC => ?_⟩⟩
  have hd : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => polynomial_complexity_bound_10 x.1.1 x.1.2 x.2.1 x.2.2 := by
    unfold polynomial_complexity_bound_10
    fun_prop
  exact ind_102.val_166.mul (ind_102.val_166.add (computable_list_bound_1 (by fun_prop) (by fun_prop) he hC hd) (.const 1)) hd

end NumberFieldEmbeddings_1
