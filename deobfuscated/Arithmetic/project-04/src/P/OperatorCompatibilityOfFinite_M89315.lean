import P.ExistsSectionDerivativeMatrix_M43400
import P.ContDiffAtComplexLinearApply_M80196

namespace E291425
open MvPolynomial

def idempotent_component_hom (S : Set ℕ) : Prop := ∃ a π : ℕ, 0 < π ∧ ∀ n ≥ a, n + π ∈ S ↔ n ∈ S

theorem idempotent_component_hom.iterated_finite_family_bound {S : Set ℕ} {a π n : ℕ} (h : ∀ n ≥ a, n + π ∈ S ↔ n ∈ S) (hn : a ≤ n) (j : ℕ) : n + π * j ∈ S ↔ n ∈ S := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, ← add_assoc, h _ (hn.trans (Nat.le_add_right _ _)), ih]
theorem idempotent_component_hom.split {a n : ℕ} (π : ℕ) (h : a ≤ n) : a + (n - a) % π + π * ((n - a) / π) = n := by
  rw [add_assoc, Nat.mod_add_div, Nat.add_sub_cancel' h]

theorem idempotent_component_hom.finset_property_of_idempotent {S : Set ℕ} (h : idempotent_component_hom S) : admissible_specialization_degrees S := by
  classical
  obtain ⟨a, π, h_loc_21154, h⟩ := h
  refine ⟨((Finset.range (a + π)).filter (· ∈ S)).image fun n => (n, if n < a then 0 else π), Set.ext fun n => ⟨fun hn => ?_, ?_⟩⟩
  · by_cases e : n < a
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn⟩), 0, rfl⟩
    · have k := idempotent_component_hom.split π (not_lt.1 e)
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.add_lt_add_left (Nat.mod_lt (n - a) h_loc_21154) a),
        (idempotent_component_hom.iterated_finite_family_bound h (Nat.le_add_right _ _) ((n - a) / π)).1 (by rwa [k])⟩), (n - a) / π, ?_⟩
      simp only [Nat.not_lt.2 (Nat.le_add_right a _), if_false]
      exact k.symm
  · rintro ⟨_, hp, j, rfl⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    have := (Finset.mem_filter.1 hm).2
    dsimp only
    split_ifs with e
    exacts [by simpa using this, (idempotent_component_hom.iterated_finite_family_bound h (not_lt.1 e) j).2 this]
theorem idempotent_component_hom.operator_compatibility_of_finite {S : Set ℕ} (h : S.Finite) : idempotent_component_hom S := h.bddAbove.elim fun b hb =>
  ⟨b + 1, 1, one_pos, fun n hn => iff_of_false (fun e => by have := hb e; omega) fun e => by have := hb e; omega⟩
theorem idempotent_component_hom.progression_property_finset_inter {ι : Type} (s : Finset ι) (S : ι → Set ℕ) (h : ∀ i ∈ s, idempotent_component_hom (S i)) : idempotent_component_hom {n | ∀ i ∈ s, n ∈ S i} := by
  choose! a π h_loc_21154 h using h
  refine ⟨s.sup a, ∏ i ∈ s, π i, Finset.prod_pos h_loc_21154, fun n hn => forall₂_congr fun i hi => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem π hi
  rw [hc]; exact idempotent_component_hom.iterated_finite_family_bound (h i hi) ((Finset.le_sup hi).trans hn) c
theorem idempotent_component_hom.progression_property_of_residue_classes {S : Set ℕ} (a π : ℕ) (hπ : 0 < π)
    (h : ∀ i < π, (∀ j, a + i + π * j ∈ S) ∨ {j | a + i + π * j ∈ S}.Finite) : idempotent_component_hom S := by
  have k : ∀ i < π, ∃ b, ∀ j ≥ b, a + i + π * (j + 1) ∈ S ↔ a + i + π * j ∈ S := fun i hi => (h i hi).elim
    (fun h => ⟨0, fun _ _ => iff_of_true (h _) (h _)⟩) fun h => h.bddAbove.elim fun b hb =>
      ⟨b + 1, fun n hn => iff_of_false (fun e => by have := hb e; omega) fun e => by have := hb e; omega⟩
  choose! b hb using k
  refine ⟨(Finset.range π).sup b * π + a, π, hπ, fun n hn => ?_⟩
  have := hb _ (Nat.mod_lt (n - a) hπ) ((n - a) / π) ((Finset.le_sup (Finset.mem_range.2 (Nat.mod_lt _ hπ))).trans
    ((Nat.le_div_iff_mul_le hπ).2 (Nat.le_sub_of_add_le hn)))
  rwa [Nat.mul_succ, ← add_assoc, idempotent_component_hom.split π ((Nat.le_add_left _ _).trans hn)] at this
theorem idempotent_component_hom.fourier_expansion_of_shift {S : Set ℕ} (a : ℕ) (h : idempotent_component_hom {n | a + n ∈ S}) : idempotent_component_hom S := by
  obtain ⟨b, π, h_loc_21154, h⟩ := h
  refine ⟨a + b, π, h_loc_21154, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right a b).trans hn)
  rw [add_assoc]; exact h m (by omega)
theorem idempotent_component_hom.theta_coordinate_products {k σ : Type} [Field k] [Finite σ] (x : ℕ → σ → k) (W : Set (MvPolynomial σ k))
    (h : ∀ A ∈ W, idempotent_component_hom {n | eval (x n) A = 0}) : idempotent_component_hom {n | ∀ A ∈ W, eval (x n) A = 0} := by
  obtain ⟨T, hT, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset W).1 (IsNoetherian.noetherian (Ideal.span W))
  refine (congrArg idempotent_component_hom (Set.ext fun n => ?_)).mpr (idempotent_component_hom.progression_property_finset_inter T _ fun A hA => h A (hT hA))
  exact ⟨fun a A hA => a A (hT hA), fun a A hA =>
    (Submodule.span_le (p := RingHom.ker (eval (x n)))).2 a (e ▸ Submodule.subset_span hA)⟩

theorem polynomial_system_finite_quotient_criterion {O σ : Type} [CommRing O] [IsDomain O] [CharZero O] [Fintype σ] [DecidableEq σ] (p : ℕ)
    (hp : p.Prime) (hunit : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : O)) (hfin : Finite (O ⧸ Ideal.span {(p : O) ^ 4}))
    (hsep : ∀ a : O, (∀ j : ℕ, (p : O) ^ j ∣ a) → a = 0) (F : σ → MvPolynomial σ O) (x : ℕ → σ → O)
    (hx : ∀ n i, x (n + 1) i = eval (x n) (F i))
    (blo_104 : ∀ n, IsUnit (eval (x n) (Matrix.of fun i j => pderiv j (F i)).det)) (H : MvPolynomial σ O) :
    idempotent_component_hom {n | eval (x n) H = 0} := by
  obtain ⟨j, π, h_loc_21154, h⟩ := PolynomialRoots_2.fiber_count_rigidity (q := (p : O) ^ 2) (by rwa [← pow_add]) F x hx blo_104 H
  exact idempotent_component_hom.progression_property_of_residue_classes j π h_loc_21154 fun i _ => or_iff_not_imp_right.2 (PolynomialRoots_2.eq_zero_of_infinite_zeros_fwd_diff hp hunit hsep _ (h i))

end E291425
