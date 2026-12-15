module
public import Mathlib

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private lemma exists_independent_spanning_subfamily {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      Submodule.span k (Set.range (u ∘ J)) = Submodule.span k (Set.range u) := by
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' k u
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq (by rw [← hr, ← commuting_matrix_polynomial_relation, finrank_span_eq_card hli])
  refine ⟨a ∘ e.symm, hli.comp _ e.symm.injective, ?_⟩
  rw [← commuting_matrix_polynomial_relation]
  exact congrArg _ (e.symm.surjective.range_comp (u ∘ a))

theorem exists_independent_bounded_expansion (v : AbsoluteValue k ℝ) {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      ∀ j, ∃ c : Fin r → k, (∀ i, v (c i) ≤ 1) ∧ u j = ∑ i, c i • u (J i) := by
  classical
  obtain ⟨J₀, h_arg_8040, -⟩ := exists_independent_spanning_subfamily u hr
  set U := Submodule.span k (Set.range u)
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range u)
  let w : α → U := fun a => ⟨u a, Submodule.subset_span ⟨a, rfl⟩⟩
  have h_linIndep_65 : LinearIndependent k (w ∘ J₀) := LinearIndependent.of_comp U.subtype h_arg_8040
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin r) k U, ⇑b = w ∘ J₀ :=
    ⟨_, Basis.coe_mk h_linIndep_65 (h_linIndep_65.span_eq_top_of_card_eq_finrank' (by simp [U, hr])).ge⟩
  have hb₀ : b.det (w ∘ J₀) = 1 := by rw [← hb, b.det_self]
  have : Nonempty (Fin r → α) := ⟨J₀⟩
  obtain ⟨J, blo_104⟩ := Finite.exists_max fun J : Fin r → α => v (b.det (w ∘ J))
  have dif_105 : b.det (w ∘ J) ≠ 0 := by
    intro h
    have h₀ : v (b.det (w ∘ J₀)) ≤ v (b.det (w ∘ J)) := blo_104 J₀
    rw [h, hb₀, map_zero, map_one] at h₀
    exact absurd h₀ (by norm_num)
  obtain ⟨h_arg_3133, h_arg_12185⟩ := b.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 dif_105)
  refine ⟨J, h_arg_3133.map' U.subtype (Submodule.ker_subtype U), fun j => ?_⟩
  let upper_half_plane_value_1 := Basis.mk h_arg_3133 h_arg_12185.ge
  refine ⟨fun i => upper_half_plane_value_1.coord i (w j), fun i => ?_, ?_⟩
  · have h := congrArg (fun f => f (w j)) (b.det_smul_mk_coord_eq_det_update h_arg_3133 h_arg_12185.ge i)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply,
      ← Function.comp_update] at h
    have h' : b.det (w ∘ J) * upper_half_plane_value_1.coord i (w j) = b.det (w ∘ Function.update J i j) := h
    have h₁ : v (b.det (w ∘ Function.update J i j)) ≤ v (b.det (w ∘ J)) := blo_104 _
    rw [← h', map_mul] at h₁
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (v.pos dif_105)
  · have h := congrArg Subtype.val (upper_half_plane_value_1.sum_repr (w j))
    simpa [upper_half_plane_value_1, w, Basis.coord_apply] using h.symm

theorem exists_independent_subfamily_span_eq_1 {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      Submodule.span k (Set.range (u ∘ J)) = Submodule.span k (Set.range u) := by
  exact exists_independent_spanning_subfamily u hr

theorem exists_independent_spanning_family (v : AbsoluteValue k ℝ) (wed_100 : IsNonarchimedean v)
    {α : Type*} [Fintype α] (u : α → V) {r : ℕ} (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧ ∀ b : α → k, (∀ j, v (b j) ≤ 1) →
      ∃ c : Fin r → k, (∀ i, v (c i) ≤ 1) ∧ ∑ j, b j • u j = ∑ i, c i • u (J i) := by
  obtain ⟨J, hli, hc⟩ := exists_independent_bounded_expansion v u hr
  choose c hc₁ hc₂ using hc
  refine ⟨J, hli, fun b hb => ⟨fun i => ∑ j, b j * c j i, fun i => ?_, ?_⟩⟩
  · refine Finset.sum_induction _ (fun x => v x ≤ 1) (fun x y hx hy => (wed_100 x y).trans (max_le hx hy))
      (by simp) fun j _ => ?_
    rw [map_mul]
    simpa using mul_le_mul (hb j) (hc₁ j i) (v.nonneg _) zero_le_one
  · calc ∑ j, b j • u j = ∑ j, b j • ∑ i, c j i • u (J i) :=
          Finset.sum_congr rfl fun j _ => congrArg _ (hc₂ j)
      _ = _ := by simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm

theorem exists_of_independent_powers_and_det {m r : Type*} [Finite m] [Fintype r] [DecidableEq r] (A : Matrix m r k)
    (hA : LinearIndependent k A.col) : ∃ I : r → m, (A.submatrix I id).det ≠ 0 := by
  classical
  let := Fintype.ofFinite m
  have height_bihomogeneous_le : LinearIndependent k A.transpose.row := by rwa [Matrix.row_transpose]
  have hr : finrank k (Submodule.span k (Set.range A.row)) = Fintype.card r := by
    rw [← A.rank_eq_finrank_span_row, ← A.rank_transpose, height_bihomogeneous_le.rank_matrix]
  obtain ⟨J, blo_104, -⟩ := exists_independent_spanning_subfamily A.row hr
  refine ⟨J ∘ Fintype.equivFin r, ?_⟩
  have h : LinearIndependent k (A.submatrix (J ∘ Fintype.equivFin r) id).row :=
    blo_104.comp _ (Fintype.equivFin r).injective
  exact ((A.submatrix _ id).isUnit_iff_isUnit_det.1 (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero

end w_arith.scalar_extension_condition_1
