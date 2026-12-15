module
public import P.ExistsLtwoCoordinate_M47965
public import P.ProductComparisonOfNeZero_M27789

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement_1

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
  {m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {b : Fin m → K}

omit [NumberField F] in
private theorem infinite_place_norm_nonneg (log_height_add_le_of_finrank_le : ∀ v s t, N v (s + t) ≤ N v s + N v t)
    (aeval_smul_of_homogeneous_2 : ∀ v (a : F) s, N v (a • s) = v a * N v s) (v : InfinitePlace F) (s : K) : 0 ≤ N v s := by
  have h0 : N v 0 = 0 := by simpa using aeval_smul_of_homogeneous_2 v 0 s
  have h1 : v (-1 : F) = 1 := by
    show v.1 (-1) = 1
    simp
  have hneg : N v (-s) = N v s := by simpa [h1] using aeval_smul_of_homogeneous_2 v (-1) s
  have := log_height_add_le_of_finrank_le v s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

omit [NumberField F] in
private def scaled_basis (h : ScaledSubspaceBasis E Λ N M b) : Basis (Fin m) F E :=
  (Basis.span h.linearIndependent).map (LinearEquiv.ofEq _ _ h.span_eq)

omit [NumberField F] in
private theorem coe_scaled_basis (h : ScaledSubspaceBasis E Λ N M b) (a : Fin m) :
    (scaled_basis h a : K) = b a := by
  simp [scaled_basis, Basis.span_apply]

omit [NumberField F] in
private theorem scaled_basis_repr_sum (h : ScaledSubspaceBasis E Λ N M b) (s : E) :
    (s : K) = ∑ i, (scaled_basis h).repr s i • b i := by
  calc (s : K) = ((∑ i, (scaled_basis h).repr s i • scaled_basis h i : E) : K) := by
        rw [(scaled_basis h).sum_repr]
    _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, coe_scaled_basis]

private def infinite_place_seminorms_of_smul (h : ScaledSubspaceBasis E Λ N M b) (log_height_add_le_of_finrank_le : ∀ v s t, N v (s + t) ≤ N v s + N v t)
    (aeval_smul_of_homogeneous_2 : ∀ v (a : F) s, N v (a • s) = v a * N v s) : symplectic_positivity_condition.InfinitePlaceSeminorms F E where
  toFun v s := N v s
  add_le v s t := log_height_add_le_of_finrank_le v s t
  smul v a s := aeval_smul_of_homogeneous_2 v a s
  bounded f w := by
    set e := scaled_basis h
    refine ⟨M * ∑ i, w (f (e i)), fun s => ?_⟩
    have hN := infinite_place_norm_nonneg log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 w s
    have hf : f s = ∑ i, e.repr s i * f (e i) := by
      conv_lhs => rw [← e.sum_repr s]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    calc w (f s) = w (∑ i, e.repr s i * f (e i)) := by rw [hf]
      _ ≤ ∑ i, w (e.repr s i) * w (f (e i)) := by
          refine (w.1.sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          exact map_mul w.1 _ _
      _ ≤ ∑ i, (M * N w s) * w (f (e i)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [scaled_basis_repr_sum h s]
          exact h.coeff_le_valuation_sum w _ i
      _ = (M * ∑ i, w (f (e i))) * N w s := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring

private def restricted_lattice (E : Submodule F K) (Λ : Submodule (𝓞 F) K) : Submodule (𝓞 F) E :=
  Λ.comap (E.subtype.restrictScalars (𝓞 F))

private theorem scaled_lattice_fg (h : ScaledSubspaceBasis E Λ N M b) : (restricted_lattice E Λ).FG := by
  set e := scaled_basis h
  have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  refine (Submodule.fg_span (Set.finite_range fun a => (M : F)⁻¹ • e a)).of_le fun s hs => ?_
  have h_mem_749 : ∑ i, e.repr s i • b i ∈ Λ := scaled_basis_repr_sum h s ▸ hs
  choose z hz using h.integral (e.repr s) h_mem_749
  have hs' : s = ∑ a, z a • ((M : F)⁻¹ • e a) := by
    conv_lhs => rw [← e.sum_repr s]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul F (z a), smul_smul]
    congr 1
    have hza : algebraMap (𝓞 F) F (z a) = (M : F) * e.repr s a := hz a
    rw [hza]
    field_simp
  rw [hs']
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem span_scaled_lattice_eq_top (h : ScaledSubspaceBasis E Λ N M b) :
    Submodule.span F (restricted_lattice E Λ : Set E) = ⊤ := by
  set e := scaled_basis h
  have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have hmem : (M : F) • e a ∈ restricted_lattice E Λ := by
    change ((M : F) • (e a : K)) ∈ Λ
    rw [coe_scaled_basis]
    exact h.smul_mem a
  have := Submodule.smul_mem (Submodule.span F (restricted_lattice E Λ : Set E)) (M : F)⁻¹
    (Submodule.subset_span hmem)
  rwa [smul_smul, inv_mul_cancel₀ hM, one_smul] at this

theorem exists_scaled_basis_bound : ∃ c : ℕ → ℕ → ℕ,
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (m M : ℕ) (E : Submodule F K)
      (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (b : Fin m → K), ScaledSubspaceBasis E Λ N M b →
      (∀ v s t, N v (s + t) ≤ N v s + N v t) → (∀ v (a : F) s, N v (a • s) = v a * N v s) →
      ∃ (f : Fin m → K) (lam : Fin m → ℝ), WeightedLatticeBasis E Λ N
        (c m (finrank ℚ F) * ((discr F).natAbs : ℝ) ^ c m (finrank ℚ F)) f lam := by
  obtain ⟨c₀, hc₀⟩ := symplectic_positivity_condition.exists_basis_with_norm_and_coeff_bounds
  refine ⟨c₀, fun F K _ _ _ _ m M E Λ N b h log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 => ?_⟩
  have : FiniteDimensional F E := Module.Finite.of_basis (scaled_basis h)
  have hm : finrank F E = m := by simpa using Module.finrank_eq_card_basis (scaled_basis h)
  obtain ⟨b', lam, N₀, C, hmem, -, hN₀, hint, hnorm, h_loc_18213, h_le_4236, h_le_5179⟩ :=
    hc₀ F E (infinite_place_seminorms_of_smul h log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2) (restricted_lattice E Λ) (scaled_lattice_fg h) (span_scaled_lattice_eq_top h)
  subst hm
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
