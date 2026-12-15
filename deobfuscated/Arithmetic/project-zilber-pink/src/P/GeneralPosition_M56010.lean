module

public import P.ArithmeticAction_M64373

@[expose] public section

open Matrix
noncomputable section
namespace Ari_102.MatrixSubspace

variable {R T : Type} [CommRing R] [Preorder T]

def matrix_relates_families {ν ν' : Type} (a' : ν' → T) (a : ν → T) (θ : Matrix ν' ν R) : Prop :=
  ∀ j' j, θ j' j ≠ 0 → a j ≤ a' j'

structure LiftableKernelTuple {W : Type} [AddCommGroup W] [Module R W] (U : T → Submodule R W) {ν μ : Type}
    [Fintype ν]
    [Fintype μ] (a : ν → T) (k : Matrix μ ν R) (y : ν → W) : Prop where
  mem : ∀ j, y j ∈ U (a j)
  ker : arithmeticAction_1 W k y = 0
  lift : ∀ {ν' : Type} [Fintype ν'] (a' : ν' → T) (z : ν' → W), (∀ j, z j ∈ U (a' j)) →
    ∃ θ : Matrix ν' ν R, matrix_relates_families a' a θ ∧ ∀ {σ : Type} (s : Matrix σ ν' R) (c : Matrix σ ν R),
      arithmeticAction_1 W s z = arithmeticAction_1 W c y → ∃ l : Matrix σ μ R, s * θ = c + l * k

variable (R T) in
abbrev GeneralPosition_1 : Type := ∀ x : (ℕ → T) × Submodule R (ℕ → R), (ℕ → R) ⧸ x.2

def rank_preserving_evaluation_bound {ν : Type} (a : ν → T) (t : T) : Submodule R (ν → R) where
  carrier := {u | ∀ n, ¬a n ≤ t → u n = 0}
  add_mem' hu wed_100 n h := by simp [hu n h, wed_100 n h]
  zero_mem' _ _ := rfl
  smul_mem' c u hu n h := by simp [hu n h]

variable (R) in
def general_position_coordinate_submodule (t : T) : Submodule R (GeneralPosition_1 R T) := Submodule.pi Set.univ fun x => (rank_preserving_evaluation_bound x.1 t).map x.2.mkQ

theorem mem_evaluation_space_iff {t : T} {w : GeneralPosition_1 R T} :
    w ∈ general_position_coordinate_submodule R t ↔ ∀ x, ∃ u ∈ rank_preserving_evaluation_bound (R := R) x.1 t, x.2.mkQ u = w x := by
  simp [general_position_coordinate_submodule, Submodule.mem_pi]
theorem general_position_submodule_monotone : Monotone (general_position_coordinate_submodule R : T → Submodule R (GeneralPosition_1 R T)) := by
  intro t t' h w hw
  refine mem_evaluation_space_iff.2 fun x => ?_
  obtain ⟨u, hu, e⟩ := mem_evaluation_space_iff.1 hw x
  exact ⟨u, fun n hn => hu n fun h' => hn (h'.trans h), e⟩
theorem submodule_map_top [OrderTop T] : general_position_coordinate_submodule R (⊤ : T) = ⊤ := by
  refine eq_top_iff.2 fun w _ => mem_evaluation_space_iff.2 fun x => ?_
  obtain ⟨u, hu⟩ := x.2.mkQ_surjective (w x)
  exact ⟨u, fun n h => absurd le_top h, hu⟩
theorem linear_relation_under_map {W : Type} [AddCommGroup W] [Module R W] {U : T → Submodule R W}
    {ν μ : Type} [Fintype ν] [Fintype μ] [DecidableEq ν] {a : ν → T} {k : Matrix μ ν R} {y : ν → W}
    (hy : ∀ j, y j ∈ U (a j))
    (hk : arithmeticAction_1 W k y = 0) (φ : W →ₗ[R] (ν → R) ⧸ LinearMap.range k.vecMulLinear)
    (hφ : ∀ j, φ (y j) = Submodule.mkQ _ (Pi.single j 1))
    (hU : ∀ t, ∀ w ∈ U t, ∃ u ∈ rank_preserving_evaluation_bound (R := R) a t, Submodule.mkQ _ u = φ w) :
    LiftableKernelTuple U a k y := by
  refine ⟨hy, hk, fun a' z hz => ?_⟩
  choose u hu h_mem_525 using fun j => hU (a' j) (z j) (hz j)
  refine ⟨Matrix.of u, fun j' j h => by_contra fun hn => h (hu j' j hn),
    fun s c aev_102 => ?_⟩
  have row : ∀ i, (s * Matrix.of u) i - c i ∈ LinearMap.range k.vecMulLinear := by
    intro i
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have h1 : (s * Matrix.of u) i = ∑ j', s i j' • u j' := by
      funext j; simp [Matrix.mul_apply, Finset.sum_apply]
    have h2 : c i = ∑ j, c i j • Pi.single j (1 : R) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h3 := congrArg φ (congrFun aev_102 i)
    simp only [binary_map_apply_eq_sum, map_sum, map_smul] at h3
    change Submodule.mkQ _ ((s * Matrix.of u) i) = Submodule.mkQ _ (c i)
    rw [h1, h2, map_sum, map_sum]
    simp only [map_smul, h_mem_525, ← hφ]
    exact h3
  choose l hl using fun i => LinearMap.mem_range.1 (row i)
  refine ⟨l, ?_⟩
  ext i j
  have := congrFun (hl i) j
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.sub_apply] at this
  rw [Matrix.add_apply, ← sub_eq_iff_eq_add', ← this]; rfl
theorem exists_generic_evaluation [OrderTop T] {ν μ : Type} [Fintype ν] [Fintype μ] (a : ν → T)
    (k : Matrix μ ν R) :
    ∃ y, LiftableKernelTuple (general_position_coordinate_submodule R) a k y := by
  classical
  set e := fun j => (Fintype.equivFin ν j : ℕ)
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin ν).injective
  set Q := LinearMap.range k.vecMulLinear
  set P := LinearMap.funLeft R R e
  set x0 := (Function.extend e a fun _ => ⊤, Q.comap P)
  have hA : ∀ j, x0.1 (e j) = a j := fun j => he.extend_apply a (fun _ => ⊤) j
  set q := fun j => x0.2.mkQ (Pi.single (e j) 1)
  have hq : ∀ j, P (Pi.single (e j) 1) = Pi.single j 1 := by
    intro j; funext i; simp [P, LinearMap.funLeft_apply, Pi.single_apply, he.eq_iff]
  refine ⟨fun j => Pi.single x0 (q j), linear_relation_under_map (fun j => ?_) ?_
    ((x0.2.mapQ Q P le_rfl).comp (LinearMap.proj x0)) (fun j => ?_) (fun t w hw => ?_)⟩
  · refine mem_evaluation_space_iff.2 fun x => ?_
    rcases eq_or_ne x x0 with rfl | h
    · refine ⟨Pi.single (e j) 1, fun n hn => Pi.single_eq_of_ne ?_ _, by simp [q]⟩
      rintro rfl; exact hn (hA j).le
    · exact ⟨0, zero_mem _, by simp [Pi.single_eq_of_ne h]⟩
  · funext m
    have hs : ∑ j, k m j • q j = 0 := by
      have : ∑ j, k m j • q j = x0.2.mkQ (∑ j, k m j • Pi.single (e j) 1) := by
        simp [q, map_sum, map_smul]
      rw [this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨Pi.single m 1, ?_⟩
      change _ = P _
      rw [map_sum]; simp only [map_smul, hq]
      funext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.single_apply]
    funext x
    rcases eq_or_ne x x0 with rfl | h
    · simpa [binary_map_apply_eq_sum, Finset.sum_apply] using hs
    · simp [binary_map_apply_eq_sum, Finset.sum_apply, Pi.single_eq_of_ne h]
  · simp [q, Submodule.mapQ_apply, hq]
  · obtain ⟨v, wed_100, hvw⟩ := mem_evaluation_space_iff.1 hw x0
    refine ⟨P v, fun n hn => wed_100 (e n) (by rwa [hA]), ?_⟩
    rw [LinearMap.comp_apply, LinearMap.proj_apply, ← hvw]; rfl
end Ari_102.MatrixSubspace
