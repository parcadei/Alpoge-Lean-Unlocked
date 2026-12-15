module
public import P.MulPowMono_M25885
public import P.ExistsScaledBasisBound_M27579
import all P.ExistsScaledBasisBound_M27579

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement_1
open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1

theorem ScaledSubspaceBasis.exists_scaled_basis_bound {G : ℕ → ℕ} (hG : Num_100 G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {b m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ}
    {u : Fin m → K} (h : ScaledSubspaceBasis E Λ N M u) (hd : finrank ℚ F ≤ b) (hm : m ≤ b)
    (log_height_add_le_of_finrank_le : ∀ v s t, N v (s + t) ≤ N v s + N v t) (aeval_smul_of_homogeneous_2 : ∀ v (a : F) s, N v (a • s) = v a * N v s) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ),
      WeightedLatticeBasis E Λ N ((jump_1 G b : ℕ) * ((discr F).natAbs : ℝ) ^ jump_1 G b) f lam := by
  have : FiniteDimensional F E := Module.Finite.of_basis (scaled_basis h)
  have h_loc_17229 : finrank F E = m := by simpa using Module.finrank_eq_card_basis (scaled_basis h)
  obtain ⟨b', lam, N₀, C, hmem, hN₀, hint, hnorm, h_loc_18213, h_le_4236, h_le_5179⟩ :=
    symplectic_positivity_condition.number_field_module_rank_bound hG hd (h_loc_17229 ▸ hm) (infinite_place_seminorms_of_smul h log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2) (scaled_lattice_fg h)
      (span_scaled_lattice_eq_top h)
  subst h_loc_17229
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, h_le_4236, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ restricted_lattice E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := h_loc_18213 a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right h_le_5179 (infinite_place_norm_nonneg log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 v _)

end w_arith.scalar_extension_condition_1
