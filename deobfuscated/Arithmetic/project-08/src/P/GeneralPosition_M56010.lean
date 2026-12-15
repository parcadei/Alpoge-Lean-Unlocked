module

public import P.ArithmeticAction_M64373

@[expose] public section

open Matrix
noncomputable section
namespace Ari_102.MatrixSubspace

variable {R T : Type} [CommRing R] [Preorder T]

def matrix_relates_families {ν ν' : Type} (a' : ν' → T) (a : ν → T) (θ : Matrix ν' ν R) : Prop :=
  ∀ j' j, θ j' j ≠ 0 → a j ≤ a' j'

structure LiftableKernelTuple {W : Type} [AddCommGroup W] [Module R W] (U : T → Submodule R W) {ν μ : Type} [Fintype ν]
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

theorem mem_evaluation_space_iff {t : T} {w : GeneralPosition_1 R T} : w ∈ general_position_coordinate_submodule R t ↔ ∀ x, ∃ u ∈ rank_preserving_evaluation_bound (R := R) x.1 t, x.2.mkQ u = w x := by
  simp only [general_position_coordinate_submodule, Submodule.mem_pi, Set.mem_univ, forall_const, Submodule.mem_map]

theorem general_position_submodule_monotone : Monotone (general_position_coordinate_submodule R : T → Submodule R (GeneralPosition_1 R T)) := fun _ _ h _ hw =>
  mem_evaluation_space_iff.2 fun x =>
    let ⟨u, hu, e⟩ := mem_evaluation_space_iff.1 hw x
    ⟨u, fun n hn => hu n fun h' => hn (h'.trans h), e⟩

theorem submodule_map_top [OrderTop T] : general_position_coordinate_submodule R (⊤ : T) = ⊤ := top_unique fun w _ =>
  mem_evaluation_space_iff.2 fun x =>
    let ⟨u, e⟩ := x.2.mkQ_surjective (w x)
    ⟨u, fun _ hn => absurd le_top hn, e⟩

theorem linear_relation_under_map {W : Type} [AddCommGroup W] [Module R W] {U : T → Submodule R W} {ν μ : Type}
    [Fintype ν] [Fintype μ] [DecidableEq ν] {a : ν → T} {k : Matrix μ ν R} {y : ν → W} (hy : ∀ j, y j ∈ U (a j))
    (hk : arithmeticAction_1 W k y = 0) (φ : W →ₗ[R] (ν → R) ⧸ LinearMap.range k.vecMulLinear)
    (hφ : ∀ j, φ (y j) = Submodule.mkQ _ (Pi.single j 1))
    (hU : ∀ t, ∀ w ∈ U t, ∃ u ∈ rank_preserving_evaluation_bound (R := R) a t, Submodule.mkQ _ u = φ w) : LiftableKernelTuple U a k y := by
  refine ⟨hy, hk, fun a' z hz => ?_⟩
  choose θ hθ index_equiv_3 using fun j => hU _ _ (hz j)
  refine ⟨of θ, fun j' j h => of_not_not fun h' => h (hθ j' j h'), fun {σ} s c h => ?_⟩
  have height_bihomogeneous_le : ∀ m, (s * of θ) m - c m ∈ LinearMap.range k.vecMulLinear := fun m => by
    have e := congrArg φ (congrFun h m)
    simp only [binary_map_apply_eq_sum, map_sum, map_smul, ← index_equiv_3, hφ] at e
    simp only [← map_smul, ← map_sum] at e
    have e₁ : (s * of θ) m = ∑ j', s m j' • θ j' := by
      ext j
      simp [mul_apply]
    have e₂ : c m = ∑ j, c m j • Pi.single j 1 := by
      ext j
      simp [Pi.single_apply]
    rw [← Submodule.Quotient.eq, e₁, e₂]
    exact e
  choose l hl using height_bihomogeneous_le
  refine ⟨of l, Matrix.ext fun m j => ?_⟩
  have e := congrFun (hl m) j
  rw [Pi.sub_apply, eq_sub_iff_add_eq] at e
  rw [← e, add_comm]
  rfl

theorem exists_generic_evaluation [OrderTop T] {ν μ : Type} [Fintype ν] [Fintype μ] (a : ν → T) (k : Matrix μ ν R) :
    ∃ y, LiftableKernelTuple (general_position_coordinate_submodule R) a k y := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ν
  let S : Submodule R (ℕ → R) := (LinearMap.range k.vecMulLinear).comap (LinearMap.funLeft R R e)
  let x : (ℕ → T) × Submodule R (ℕ → R) := (Function.extend e a fun _ => ⊤, S)
  let inc : (ℕ → R) →ₗ[R] GeneralPosition_1 R T := LinearMap.single R (fun x : (ℕ → T) × Submodule R (ℕ → R) => (ℕ → R) ⧸ x.2) x ∘ₗ
    S.mkQ
  have h_loc_1503 : ∀ u, inc u x = S.mkQ u := fun u => Pi.single_eq_same x _
  have h_ne_119 : ∀ u, ∀ x' ≠ x, inc u x' = 0 := fun u x' h =>
    Pi.single_eq_of_ne (M := fun x : (ℕ → T) × Submodule R (ℕ → R) => (ℕ → R) ⧸ x.2) h _
  have h_loc_1044 : ∀ j, x.1 (e j) = a j := he.extend_apply a fun _ => ⊤
  have hbasis : ∀ j, LinearMap.funLeft R R e (Pi.single (e j) 1) = Pi.single j 1 := fun j => by
    ext i
    simp [LinearMap.funLeft_apply, Pi.single_apply, he.eq_iff]
  refine ⟨fun j => inc (Pi.single (e j) 1), linear_relation_under_map (fun j => mem_evaluation_space_iff.2 fun x' => ?_) ?_
    (S.mapQ _ (LinearMap.funLeft R R e) le_rfl ∘ₗ LinearMap.proj x) (fun j => ?_) fun t w hw => ?_⟩
  · by_cases h : x' = x
    · subst h
      refine ⟨Pi.single (e j) 1, fun n hn => Pi.single_eq_of_ne ?_ _, (h_loc_1503 _).symm⟩
      rintro rfl
      exact hn (h_loc_1044 j).le
    · exact ⟨0, Submodule.zero_mem _, (map_zero _).trans (h_ne_119 _ _ h).symm⟩
  · funext m
    have hm : ∑ j, k m j • (Pi.single (e j) 1 : ℕ → R) ∈ S := by
      refine ⟨Pi.single m 1, ?_⟩
      simp only [map_sum, map_smul, hbasis]
      ext j
      simp [Pi.single_apply]
    simp only [binary_map_apply_eq_sum, ← map_smul, ← map_sum, Pi.zero_apply]
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hm, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, h_loc_1503, ← hbasis]
    rfl
  · obtain ⟨u, hu, map_partial_sum⟩ := mem_evaluation_space_iff.1 hw x
    refine ⟨u ∘ e, fun j hj => hu (e j) ?_, ?_⟩
    · rwa [h_loc_1044]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, ← map_partial_sum]
      rfl

end Ari_102.MatrixSubspace
