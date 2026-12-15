module
public import P.RootValuationBound_M07391

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.is_valuation_preserving
open IntermediateField
open scoped NNReal

namespace root_valuation_bound_3

variable {F : Type} [Field F] [Algebra base_field F]

theorem kaehler_differential_pow (y : F) (n : ℕ) :
    KaehlerDifferential.D base_field F (y ^ n) = ((n : F) * y ^ (n - 1)) • KaehlerDifferential.D base_field F y := by
  rw [Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]

def Num_100 (v : Valuation F ℝ≥0) (N : Submodule v.integer Ω[F⁄base_field]) (x : F) : Prop :=
  v x ≤ 1 ∧ KaehlerDifferential.D base_field F x ∈ N

variable {v : Valuation F ℝ≥0} {N : Submodule v.integer Ω[F⁄base_field]}

theorem smul_mem_of_projector_data {x : F} (hx : v x ≤ 1) {ω : Ω[F⁄base_field]} (hω : ω ∈ N) : x • ω ∈ N :=
  N.smul_mem (⟨x, (Valuation.mem_integer_iff v x).2 hx⟩ : v.integer) hω

theorem Num_100.add {x z : F} (hx : Num_100 v N x) (hz : Num_100 v N z) : Num_100 v N (x + z) :=
  ⟨(v.map_add x z).trans (max_le hx.1 hz.1), by rw [map_add]; exact N.add_mem hx.2 hz.2⟩

theorem Num_100.mul {x z : F} (hx : Num_100 v N x) (hz : Num_100 v N z) : Num_100 v N (x * z) :=
  ⟨by rw [map_mul]; exact mul_le_one' hx.1 hz.1,
    by rw [Derivation.leibniz]; exact N.add_mem (smul_mem_of_projector_data hx.1 hz.2) (smul_mem_of_projector_data hz.1 hx.2)⟩

theorem prime_power_window_algebra_map {c : base_field} (hc : v (algebraMap base_field F c) ≤ 1) : Num_100 v N (algebraMap base_field F c) :=
  ⟨hc, by rw [Derivation.map_algebraMap]; exact N.zero_mem⟩

theorem Num_100.pow {x : F} (hx : Num_100 v N x) (n : ℕ) : Num_100 v N (x ^ n) := by
  induction n with
  | zero => simpa using prime_power_window_algebra_map (N := N) (c := 1) (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem lie_word_bound_sum {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ j ∈ s, Num_100 v N (f j)) :
    Num_100 v N (∑ j ∈ s, f j) :=
  Finset.sum_induction f (Num_100 v N) (fun _ _ ha hb => ha.add hb)
    (by simpa using prime_power_window_algebra_map (N := N) (c := 0) (by simp)) h

end root_valuation_bound_3

open root_valuation_bound_3 in
public theorem root_valuation_le : root_valuation_bound_3 := by
  intro E F _ _ _ _ _ _ v g p T i y β h_le_6850 hfin hT hy hβ heq hrep
  set adjoint_relation_of_local_coordinates : Fin g → F := algebraMap E F ∘ T with adj_101
  set T' : Fin g → F := Function.update adjoint_relation_of_local_coordinates i y with hT'
  let N : Submodule v.integer Ω[F⁄base_field] := Submodule.span v.integer (Set.range fun k => KaehlerDifferential.D base_field F (T' k))
  have hmem : ∀ k, v (T' k) ≤ 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa [hT'] using hy
    · simpa [hT', Function.update_of_ne hk, adj_101, Valuation.comap_apply] using hT.mem k
  have h_loc_21652 : ∀ k, Num_100 v N (T' k) := fun k => ⟨hmem k, Submodule.subset_span ⟨k, rfl⟩⟩
  have h_loc_21722 : Num_100 v N y := by simpa [hT'] using h_loc_21652 i
  have h_loc_15111 : Num_100 v N (adjoint_relation_of_local_coordinates i) := by
    have : adjoint_relation_of_local_coordinates i = algebraMap E F (T i) := rfl
    rw [this, ← heq]
    exact (h_loc_21722.pow p).add (lie_word_bound_sum _ _ fun j hj =>
      (prime_power_window_algebra_map (hβ j (Finset.mem_range.1 hj))).mul (h_loc_21722.pow j))
  have h_loc_6631 : ∀ k, Num_100 v N (adjoint_relation_of_local_coordinates k) := by
    intro k
    by_cases hk : k = i
    · subst hk; exact h_loc_15111
    · have := h_loc_21652 k
      rwa [hT', Function.update_of_ne hk] at this
  have h_loc_11774 : ∀ a : E, v (algebraMap E F a) ≤ 1 → Num_100 v N (algebraMap E F a) := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := hT.span a (by simpa [Valuation.comap_apply] using ha)
    refine ⟨ha, ?_⟩
    have := congrArg (KaehlerDifferential.map base_field base_field E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [this]
    refine N.sum_mem fun k _ => ?_
    rw [← algebraMap_smul F (b k)]
    exact smul_mem_of_projector_data (by simpa [Valuation.comap_apply] using hb k) (h_loc_6631 k).2
  set h : F := (p : F) * y ^ (p - 1) + ∑ j ∈ Finset.range p, algebraMap base_field F (β j) * ((j : F) * y ^ (j - 1))
  have h_loc_17854 : KaehlerDifferential.D base_field F (adjoint_relation_of_local_coordinates i) = h • KaehlerDifferential.D base_field F y := by
    have : adjoint_relation_of_local_coordinates i = algebraMap E F (T i) := rfl
    rw [this, ← heq, map_add, map_sum, kaehler_differential_pow, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, kaehler_differential_pow]
    simp only [mul_smul]
  have h_loc_5897 : AlgebraicIndependent base_field adjoint_relation_of_local_coordinates :=
    hT.basis.1.map' (f := IsScalarTower.toAlgHom base_field E F) (algebraMap E F).injective
  have h_loc_10432 : Dua_100 base_field adjoint_relation_of_local_coordinates := by
    refine ⟨h_loc_5897, ?_⟩
    have := hT.basis.2
    have : Module.Finite (adjoin base_field (Set.range T)) F := Module.Finite.trans E F
    have e : (adjoin base_field (Set.range T)).map (IsScalarTower.toAlgHom base_field E F) = adjoin base_field (Set.range adjoint_relation_of_local_coordinates) := by
      rw [adjoin_map, adj_101, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin base_field (Set.range T)).equivMap
      (IsScalarTower.toAlgHom base_field E F)).trans (equivOfEq e)).toRingEquiv (RingEquiv.refl F) (RingHom.ext fun _ => rfl)
  set d : Fin g → F := Function.update (fun _ => 1) i h
  have hrel : ∀ k, KaehlerDifferential.D base_field F (adjoint_relation_of_local_coordinates k) =
      ∑ j, Matrix.diagonal d k j • KaehlerDifferential.D base_field F (T' j) := by
    intro k
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hk : k = i
    · subst hk; simp [d, hT', h_loc_17854]
    · simp [d, hT', Function.update_of_ne hk]
  have complex_function_pairing := (h_le_6850 base_field F g T').1 1 adjoint_relation_of_local_coordinates (Matrix.diagonal d) hrel
  have eva_108 : gram_form_eq_quadratic_of_sum base_field 1 adjoint_relation_of_local_coordinates ≠ 0 := (h_le_6850 base_field F g adjoint_relation_of_local_coordinates).2.1.1 h_loc_5897
  have hne' : gram_form_eq_quadratic_of_sum base_field 1 T' ≠ 0 := by
    intro h0
    apply eva_108
    rw [complex_function_pairing]
    simp only [gram_form_eq_quadratic_of_sum, one_smul] at h0 ⊢
    rw [h0, smul_zero]
  have h_loc_13300 : AlgebraicIndependent base_field T' := (h_le_6850 base_field F g T').2.1.2 hne'
  refine ⟨((h_le_6850 base_field F g adjoint_relation_of_local_coordinates).2.2 h_loc_10432).2.1 T' h_loc_13300, hmem, fun f hf => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hrep f hf
  have hlo_168 : Num_100 v N (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) :=
    lie_word_bound_sum _ _ fun j _ => (h_loc_11774 (a j) (ha j)).mul (h_loc_21722.pow j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun v.integer).1 hlo_168.2
  exact ⟨fun k => (c k : F), fun k => (c k).2, hc.symm⟩

end w_arith.AbelianHeights_1.Dual.is_valuation_preserving
