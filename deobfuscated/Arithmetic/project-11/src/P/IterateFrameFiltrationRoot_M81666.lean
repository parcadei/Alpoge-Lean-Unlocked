import P.WeightIntCast_M71712
import P.ArithmeticSpecialization_M18837

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open MvPolynomial IntegralPolynomialModel

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def iterate_frame_filtration {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
    {Φ : MultiplicativeAlgebraFiltration_1 K R s H} {B : Type} [DecidableEq B] (𝒯 : FilteredUnitFamily p K Φ g B)
    (η : B → Fin m → polynomial_coordinate_ring R s m) (N : ℕ) (Q₀ : polynomial_coordinate_ring R s m) :
    ℕ → B → polynomial_coordinate_ring R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      pair_cost_le_of_minimal (𝒯.pos β) (η β) (𝒯.exchange β h).witt_witness_value_1 N
        (iterate_frame_filtration 𝒯 η N Q₀ n (𝒯.parent β))

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
  {Φ : MultiplicativeAlgebraFiltration_1 K R s H} {B : Type} [DecidableEq B] (𝒯 : FilteredUnitFamily p K Φ g B)
  (η : B → Fin m → polynomial_coordinate_ring R s m) (N : ℕ)

omit [CharP K p] [DecidableEq B] in
private theorem eq_root_of_depth_zero {β : B} (h : 𝒯.depth β = 0) : β = 𝒯.root := by
  by_contra hβ
  have := (𝒯.step β hβ).1
  omega

omit [CharP K p] in
theorem iterate_frame_filtration_root (Q₀ : polynomial_coordinate_ring R s m) (n : ℕ) :
    iterate_frame_filtration p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [iterate_frame_filtration]

omit [CharP K p] in
private theorem iterate_frame_filtration_child (Q₀ : polynomial_coordinate_ring R s m) (n : ℕ) {β : B}
    (h : β ≠ 𝒯.root) :
    iterate_frame_filtration p K 𝒯 η N Q₀ (n + 1) β =
      pair_cost_le_of_minimal (𝒯.pos β) (η β) (𝒯.exchange β h).witt_witness_value_1 N
        (iterate_frame_filtration p K 𝒯 η N Q₀ n (𝒯.parent β)) := by
  simp [iterate_frame_filtration, h]

omit [CharP K p] in
theorem exists_linear_frame_iteration (n : ℕ) (β : B) :
    ∃ L : polynomial_coordinate_ring R s m →ₗ[R] polynomial_coordinate_ring R s m, ∀ Q₀,
      iterate_frame_filtration p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, iterate_frame_filtration_root]; rfl⟩
    obtain ⟨L, hL⟩ := ih (𝒯.parent β)
    refine ⟨LinearMap.mulLeft R (C ((𝒯.exchange β h).witt_witness_value_1 ^ N)) ∘ₗ
      (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
      fun Q₀ => ?_⟩
    rw [iterate_frame_filtration_child 𝒯 η N Q₀ n h, hL]
    rfl

omit [CharP K p] in
private theorem iterate_frame_filtration_stable (Q₀ : polynomial_coordinate_ring R s m) {n n' : ℕ} {β : B}
    (hn : 𝒯.depth β ≤ n) (hn' : 𝒯.depth β ≤ n') :
    iterate_frame_filtration p K 𝒯 η N Q₀ n β = iterate_frame_filtration p K 𝒯 η N Q₀ n' β := by
  induction n generalizing n' β with
  | zero =>
    rw [eq_root_of_depth_zero 𝒯 (Nat.le_zero.1 hn)]
    cases n' <;> simp [iterate_frame_filtration]
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · subst h
      cases n' <;> simp [iterate_frame_filtration]
    have hlt := (𝒯.step β h).1
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [iterate_frame_filtration_child 𝒯 η N Q₀ n h, iterate_frame_filtration_child 𝒯 η N Q₀ k h,
      ih (n' := k) (β := 𝒯.parent β) (by omega) (by omega)]

omit [CharP K p] in
theorem parent_frame_filtration_bound (Q₀ : polynomial_coordinate_ring R s m) {β : B} (h : β ≠ 𝒯.root) :
    iterate_frame_filtration p K 𝒯 η N Q₀ (𝒯.depth β) β =
      pair_cost_le_of_minimal (𝒯.pos β) (η β) (𝒯.exchange β h).witt_witness_value_1 N
      (iterate_frame_filtration p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)) := by
  have hlt := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.depth β = r + 1 := ⟨𝒯.depth β - 1, by omega⟩
  rw [hr, iterate_frame_filtration_child 𝒯 η N Q₀ r h,
    iterate_frame_filtration_stable 𝒯 η N Q₀ (n := r) (n' := 𝒯.depth (𝒯.parent β)) (by omega) le_rfl]

theorem parent_frame_coeff_compatibility
    (hη : ∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
      (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f (𝒯.ξ (𝒯.parent β) (𝒯.pos β)) →
      (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (eval_witt_polynomial_1 p K
          (fun o : Option (Fin s) => o.elim Y x) (𝒯.exchange β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
        eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j))
    (Q₀ : polynomial_coordinate_ring R s m) (A : Type) [CommRing A] [Algebra K A]
    (z : 𝒯.WittCoordinatePoint p K m A) (β : B) :
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
        (iterate_frame_filtration p K 𝒯 η N Q₀ (𝒯.depth β) β) := by
  induction hn : 𝒯.depth β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  subst hn
  by_cases hr : β = 𝒯.root
  · subst hr
    simp [iterate_frame_filtration_root, 𝒯.root_mul_prod_inverse_eq_one]
  have h_loc_15574 : (fun v : Fin s × Fin m => eval₂ z.f.toRingHom
      (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
      (if v.1 = 𝒯.pos β then η β v.2 else X v)) =
      fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1) := by
    funext v
    split_ifs with wed_100
    · rw [wed_100]
      exact (hη β hr A z.f _ _ (z.coeff_zero _ _) (z.coeff_zero β) (z.exchange_coeff_eq_zero β hr)
          v.2).symm
    · rw [eval₂_X]
      exact (z.coeff_eq β hr v.1 wed_100 _ v.2.isLt).symm
  have h_loc_10984 : z.f (𝒯.exchange β hr).witt_witness_value ^ N * z.f (𝒯.exchange β hr).witt_witness_value_1 ^ N
      = 1 := by
    rw [← mul_pow, ← map_mul, witt_witness_mul_inverse, map_one, one_pow]
  have h_loc_8391 := eval₂Hom_bind₁ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
    (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v)
    (iterate_frame_filtration p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β))
  simp only [coe_eval₂Hom] at h_loc_8391
  rw [parent_frame_filtration_bound 𝒯 η N Q₀ hr, pair_cost_le_of_minimal, eval₂_mul, eval₂_C, aeval_eq_bind₁, h_loc_8391, h_loc_15574,
    𝒯.gen_prod_eq_neg_parent β hr, map_mul, mul_pow,
    ih _ (𝒯.step β hr).1 (𝒯.parent β) rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  linear_combination (-(z.f (𝒯.jac (𝒯.parent β)) ^ N * eval₂ (z.f : R →+* A)
    (fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1))
    (iterate_frame_filtration p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)))) * h_loc_10984

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
