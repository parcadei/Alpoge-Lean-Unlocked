import P.OrderedRootData_M33554
import Mathlib.RingTheory.Nullstellensatz
noncomputable section
namespace w_arith.EffectiveForm_1
namespace SubfieldCoordinates
open MvPolynomial V.SchemeSetting_1 SearchHeights_1

def homogeneous_relation_matrix {R : Type} (x y : ℕ → R) (i : ℕ) : R := if i % 2 = 0 then x (i / 2) else y (i / 2)

theorem different_bound (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y = homogeneous_relation_matrix x y := rfl

theorem val_map_ring_hom {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : Sea_100) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold Sea_100.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem map_relation_matrix_2 {R S : Type} (f : R → S) (x y : ℕ → R) :
    (fun i => f (homogeneous_relation_matrix x y i)) = homogeneous_relation_matrix (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; unfold homogeneous_relation_matrix; split_ifs <;> rfl

theorem val_congr_of_eq_on_support {R : Type} [CommRing R] (c : Sea_100) (u v : ℕ → R) (h : ∀ m ∈ c, ∀ i ∈ m.2, u i = v i) :
    c.val u = c.val v := by
  unfold Sea_100.val
  congr 1
  apply List.map_congr_left
  intro m hm
  congr 2
  exact List.map_congr_left (h m hm)

def exists_uniform_lattice_bound_1 (E : List Sea_100) : ℕ := (E.flatMap fun c => c.flatMap fun m => m.2).sum + 1

theorem index_lt_lattice_bound (E : List Sea_100) {c : Sea_100} (hc : c ∈ E) {m : Bool × List ℕ} (hm : m ∈ c) {i : ℕ}
    (hi : i ∈ m.2) : i < exists_uniform_lattice_bound_1 E := by
  have : i ∈ E.flatMap fun c => c.flatMap fun m => m.2 :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨m, hm, hi⟩⟩
  exact Nat.lt_succ_of_le (List.le_sum_of_mem this)

theorem relation_value_eq {R : Type} [CommRing R] (E : List Sea_100) {c : Sea_100} (hc : c ∈ E) (x y y' : ℕ → R)
    (h : ∀ j < exists_uniform_lattice_bound_1 E, y j = y' j) : c.val (homogeneous_relation_matrix x y) = c.val (homogeneous_relation_matrix x y') := by
  refine val_congr_of_eq_on_support c _ _ fun m hm i hi => ?_
  unfold homogeneous_relation_matrix
  split_ifs
  · rfl
  · exact h _ (lt_of_le_of_lt (Nat.div_le_self _ _) (index_lt_lattice_bound E hc hm hi))

theorem transfer {F Ω₁ Ω₂ : Type} [Field F] [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] (f₁ : F →+* Ω₁)
    (f₂ : F →+* Ω₂) (a : ℕ → F) (E : List Sea_100) (y : ℕ → Ω₁)
    (hy : ∀ c ∈ E, c.val (homogeneous_relation_matrix (fun j => f₁ (a j)) y) = 0) :
    ∃ y' : ℕ → Ω₂, (∀ c ∈ E, c.val (homogeneous_relation_matrix (fun j => f₂ (a j)) y') = 0) ∧
      ∀ i, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ f₂ (y' i) = 0 := by
  classical
  let m := exists_uniform_lattice_bound_1 E
  let Y : ℕ → MvPolynomial (Fin m) F := fun j => if h : j < m then X ⟨j, h⟩ else 0
  let g : Sea_100 → MvPolynomial (Fin m) F := fun c => c.val (homogeneous_relation_matrix (fun j => C (a j)) Y)
  let I : Ideal (MvPolynomial (Fin m) F) := Ideal.span {p | ∃ c ∈ E, p = g c}
  have hI : I ≠ ⊤ := by
    intro htop
    let ev : MvPolynomial (Fin m) F →+* Ω₁ := eval₂Hom f₁ fun i => y i
    have hle : I ≤ RingHom.ker ev := by
      rw [Ideal.span_le]
      rintro p ⟨c, hc, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, g]
      rw [← val_map_ring_hom ev, map_relation_matrix_2]
      have e := relation_value_eq (R := Ω₁) E hc (fun j => f₁ (a j)) (fun i => ev (Y i)) y fun j hj => by simp [ev, Y, show j < m from hj]
      rw [show (fun i => ev (C (a i))) = fun j => f₁ (a j) from funext fun i => by simp [ev], e]
      exact hy c hc
    have h1 := hle (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin m) F) ∈ I)
    simp at h1
  obtain ⟨z, hz⟩ : (zeroLocus (AlgebraicClosure F) I).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have := vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F) I
    rw [h0, vanishingIdeal_empty, eq_comm, Ideal.radical_eq_top] at this
    exact hI this
  let _ := f₂.toAlgebra
  let σ : AlgebraicClosure F →ₐ[F] Ω₂ := IsAlgClosed.lift
  refine ⟨fun j => if h : j < m then σ (z ⟨j, h⟩) else 0, fun c hc => ?_, fun i => ?_⟩
  · have h0 : aeval z (g c) = 0 := (mem_zeroLocus_iff.mp hz) _ (Ideal.subset_span ⟨c, hc, rfl⟩)
    have h1 := congrArg σ h0
    rw [map_zero] at h1
    simp only [g] at h1
    rw [← val_map_ring_hom (aeval (R := F) z), map_relation_matrix_2, ← val_map_ring_hom σ, map_relation_matrix_2] at h1
    refine Eq.trans ?_ h1
    congr 1
    funext j
    unfold homogeneous_relation_matrix
    split_ifs with h2
    · simp [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    · simp only [Y]
      split_ifs with h3 <;> simp
  · by_cases h : i < m
    · obtain ⟨p, hp, hp0⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) (z ⟨i, h⟩)).algHom σ
      refine ⟨p, hp, ?_⟩
      simpa [h, Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp0
    · exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩

end SubfieldCoordinates
end w_arith.EffectiveForm_1
