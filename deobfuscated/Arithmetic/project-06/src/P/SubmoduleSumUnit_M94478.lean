module

public import P.ExistsResidueSpecialization_M66984
public import P.PowUnit_M60539
public import P.Core_M38654
public import P.UniformTestBounds_M18542

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.weighted_atlas_transform
variable {K : Type} [Field K] {M N P : Fin_101.{0} K}

theorem submodule_sum_unit (A : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : Unit => A) = A :=
  int_102.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem matrix_action_comp_left {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    arithmeticAction_1 W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ arithmeticAction_1 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [binary_map_apply_eq_sum, map_sum]

def FiniteRankMeasureHom.finite_rank_of_rel_le (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    FiniteRankMeasureHom M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  app_sup A B := Subtype.ext (Submodule.map_sup _ _ _)
  map_polynomial_action t A := Subtype.ext <| by
    change (A.1.map _).map _ = (A.1.map _).map _
    rw [← Submodule.map_comp, ← Submodule.map_comp, matrix_action_comp_left]
  exists_eval_growth_lipschitz {ι} _ A B h := by
    rw [← Fin_101.relative_rank_eq_sub h, ← Fin_101.relative_rank_eq_sub (M := N) (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (rel ι A B h)
  app_bot ι _ := Subtype.ext (Submodule.map_bot _)

section IteratedIdealBounds
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem lift_quotient_submodule_le_iff {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    int_102.lift_quotient_submodule A B S ≤ int_102.lift_quotient_submodule A B T ↔ S ≤ T := by
  refine ⟨fun h q hq => ?_, fun h x ⟨hx, hS⟩ => ⟨hx, h hS⟩⟩
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
  obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
  exact (h (show (fun p : ι × κ => (y p.1).1 p.2) ∈ int_102.lift_quotient_submodule A B S from ⟨fun i => (y i).2, hq⟩)).2

theorem mem_lift_bottom_iff_rows_mem {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ int_102.lift_quotient_submodule A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  constructor
  · rintro ⟨hx, h0⟩ i
    exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun (show _ = 0 from h0) i)
  · exact fun hx => ⟨fun i => h (hx i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (hx i)⟩

open Classical in
def basis_image_matrix (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem basis_matrix_action_apply {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => arithmeticAction_1 M.W (basis_image_matrix ι t) x (i, k)) = arithmeticAction_1 M.W t fun k => x (i, k) := by
  funext k
  rw [binary_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [basis_image_matrix, hj]) (by simp)]
  simp [binary_map_apply_eq_sum, basis_image_matrix]

theorem finite_rank_comparison {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : FiniteRankMeasureHom (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA (Fin_101.rel_ne_top_of_generic_fiberwise _ _)) (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq P Q hQP (Fin_101.rel_ne_top_of_generic_fiberwise _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ int_102.lift_quotient_submodule P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ int_102.lift_quotient_submodule A B T.1, ((fun k => x ((), k)) - arithmeticAction_1 M.W t fun k => y ((), k)) ∈ Q.1 := by
  let g : A.1 →ₗ[K] P.1 := ((arithmeticAction_1 M.W t).domRestrict A.1).codRestrict P.1 fun a => hA ⟨a.1, a.2, rfl⟩
  let f : (A.1 ⧸ B.1.comap A.1.subtype) →ₗ[K] (P.1 ⧸ Q.1.comap P.1.subtype) :=
    Submodule.mapQ _ _ g fun a ha => hB ⟨a.1, ha, rfl⟩
  have key : ∀ (ι : Type) [Fintype ι] (T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)),
      int_102.lift_quotient_submodule P Q (T.map (f.compLeft ι)) = (int_102.lift_quotient_submodule A B T).map (arithmeticAction_1 M.W (basis_image_matrix ι t)) ⊔ int_102.lift_quotient_submodule P Q ⊥ := by
    intro ι _ T
    refine le_antisymm ?_ (sup_le ?_ (lift_quotient_submodule_le_iff.2 bot_le))
    · rintro x ⟨hx, q, hq, e⟩
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
      obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
      refine Submodule.mem_sup.2 ⟨_, ⟨fun p => (y p.1).1 p.2, ⟨fun i => (y i).2, hq⟩, rfl⟩,
        x - arithmeticAction_1 M.W (basis_image_matrix ι t) fun p => (y p.1).1 p.2, (mem_lift_bottom_iff_rows_mem hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      have := (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = Submodule.Quotient.mk (g (y i)) from
        (congrFun e i).symm)
      have e' := basis_matrix_action_apply t (fun p => (y p.1).1 p.2) i
      change ((fun k => x (i, k)) - fun k => arithmeticAction_1 M.W (basis_image_matrix ι t) (fun p => (y p.1).1 p.2) (i, k)) ∈ Q.1
      rw [e']
      exact this
    · rintro _ ⟨y, ⟨hy, hT⟩, rfl⟩
      refine ⟨fun i => basis_matrix_action_apply t y i ▸ hA ⟨_, hy i, rfl⟩, _, hT, funext fun i => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (basis_matrix_action_apply t y i).symm)
  have mem : ∀ (ι : Type) [Fintype ι] (T : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA (Fin_101.rel_ne_top_of_generic_fiberwise _ _)).Sub ι),
      T.1.map (f.compLeft ι) ∈ (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq P Q hQP (Fin_101.rel_ne_top_of_generic_fiberwise _ _)).D ι := fun ι _ T => by
    have := M.sup_mem (M.map_mem (basis_image_matrix ι t) T.2) ((int_102.sq_le_sum_norm_pow_sq P Q hQP).bot_mem ι)
    exact (congrArg (· ∈ M.D (ι × κ')) (key ι T.1)).mpr this
  refine ⟨FiniteRankMeasureHom.finite_rank_of_rel_le f mem fun ι _ T T' _ => ?_, fun T x => ?_⟩
  · let O : M.Sub (ι × κ') := ⟨int_102.lift_quotient_submodule P Q ⊥, (int_102.sq_le_sum_norm_pow_sq P Q hQP).bot_mem ι⟩
    have := (M.rel_finset_sup_le_integral _ _ O).trans (M.rel_map_le (basis_image_matrix ι t) ⟨int_102.lift_quotient_submodule A B T.1, T.2⟩ ⟨int_102.lift_quotient_submodule A B T'.1, T'.2⟩)
    refine le_of_eq_of_le ?_ this
    exact congrArg₂ M.rel (Subtype.ext (key ι T.1)) (Subtype.ext (key ι T'.1))
  · refine (iff_of_eq (congrArg (x ∈ ·) (key Unit T.1))).trans ⟨fun hx => ?_, fun ⟨y, hy, hx⟩ => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨y, hy, ?_⟩
      rw [← basis_matrix_action_apply]
      convert (mem_lift_bottom_iff_rows_mem hQP).1 hc () using 1
      funext k
      simp
    · refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, x - arithmeticAction_1 M.W (basis_image_matrix Unit t) y,
        (mem_lift_bottom_iff_rows_mem hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      rw [← basis_matrix_action_apply] at hx
      exact hx
end IteratedIdealBounds

end Ari_102.weighted_atlas_transform
