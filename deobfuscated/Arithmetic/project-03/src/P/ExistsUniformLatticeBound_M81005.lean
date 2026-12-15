module
public import P.ExistsAgreeingFunctional_M33062
public import P.MonicSpecializationBound_M73552

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField Module AbcStatement_1

private lemma exists_independent_spanning_subfamily {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (S : Submodule ℤ M) {r : ℕ} (hr : finrank ℤ M ≤ r) :
    ∃ u : Fin r → M, Submodule.span ℤ (Set.range u) = S := by
  obtain ⟨m, coordinate_weight_family⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ M) S
  have hm : m ≤ r := by
    have := Submodule.finrank_le S
    rw [finrank_eq_card_basis coordinate_weight_family, Fintype.card_fin] at this
    exact this.trans hr
  refine ⟨fun j => if h : (j : ℕ) < m then (coordinate_weight_family ⟨j, h⟩ : M) else 0, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs
    exacts [(coordinate_weight_family _).2, S.zero_mem]
  · intro x hx
    have h1 : (⟨x, hx⟩ : S) ∈ Submodule.span ℤ (Set.range coordinate_weight_family) := coordinate_weight_family.span_eq ▸ Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := S.subtype) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨i, i.2.trans_le hm⟩, by simp [i.2]⟩

theorem exists_uniform_lattice_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], finrank ℚ F = d →
    ∀ (n : ℕ) (f : Fin n → K) (Λ : Submodule (𝓞 F) K) (N : ℕ), LinearIndependent F f → (∀ a, f a ∈ Λ) → 0 < N →
      (∀ s ∈ Λ, ∃ c : Fin n → 𝓞 F, (N : F) • s = ∑ a, (c a : F) • f a) →
      ∃ P : Fin ((d + 1) * n) → Fin n → F,
        (∀ i a, ht (P i a) ≤ C * (1 + Real.log N + Real.log |(discr F : ℝ)|)) ∧
        Submodule.span (𝓞 F) (Set.range fun i => ∑ a, P i a • f a) = Λ ∧
        Submodule.span F (Set.range fun i => ∑ a, P i a • f a) = Submodule.span F (Set.range f) := by
  obtain ⟨C₀, hC₀, h_loc_19040⟩ := exists_integral_approximation_1 d
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro F K _ _ _ _ hd n f Λ N _ h_arg_13054 hN hΛ
  have eval2_smul_of_is_homogeneous : ∀ (x : 𝓞 F) (y : K), x • y = (x : F) • y := fun x y => (algebraMap_smul F x y).symm
  have lie_103 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  choose B hB using h_loc_19040 F hd
  let φ : (Fin n → 𝓞 F) →ₗ[𝓞 F] K := Fintype.linearCombination (𝓞 F) fun a => (N : F)⁻¹ • f a
  have hφ : ∀ c, φ c = ∑ a, ((c a : F) / N) • f a := by
    intro c
    simp [φ, Fintype.linearCombination_apply, eval2_smul_of_is_homogeneous, smul_smul, div_eq_mul_inv]
  have hrank : finrank ℤ (Fin n → 𝓞 F) ≤ d * n := by
    rw [Module.finrank_pi_fintype]
    simp [RingOfIntegers.rank, hd, mul_comm]
  obtain ⟨u, hu⟩ := exists_independent_spanning_subfamily ((Λ.comap φ).restrictScalars ℤ) hrank
  have h_mem_1334 : ∀ j, φ (u j) ∈ Λ := fun j =>
    (hu ▸ Submodule.subset_span ⟨j, rfl⟩ : u j ∈ (Λ.comap φ).restrictScalars ℤ)
  let Q : Fin n ⊕ Fin (d * n) → Fin n → F := Sum.elim (fun i a => if i = a then 1 else 0)
    fun j a => (u j a : F) / N - (B ((u j a : F) / N) : F)
  let e : Fin ((d + 1) * n) ≃ Fin n ⊕ Fin (d * n) := (finCongr (by ring)).trans finSumFinEquiv.symm
  have h_loc_3705 : ∀ i, ∑ a, Q (Sum.inl i) a • f a = f i := by simp [Q, ite_smul]
  have h_le_3344 : ∀ j, ∑ a, Q (Sum.inr j) a • f a = φ (u j) - ∑ a, B ((u j a : F) / N) • f a := by
    intro j
    rw [hφ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [eval2_smul_of_is_homogeneous, ← sub_smul]
    rfl
  have hrange : (Set.range fun i => ∑ a, Q (e i) a • f a) = Set.range fun x => ∑ a, Q x a • f a :=
    EquivLike.range_comp (fun x => ∑ a, Q x a • f a) e
  refine ⟨fun i => Q (e i), fun i a => ?_, ?_, ?_⟩
  · show ht (Q (e i) a) ≤ _
    generalize e i = y
    rcases y with i | j
    · simp only [Q, Sum.elim_inl]
      have : 0 ≤ (C₀ + 2) * (1 + Real.log N + Real.log |(discr F : ℝ)|) := by
        apply mul_nonneg <;> linarith
      split_ifs <;> simpa
    · simp only [Q, Sum.elim_inr]
      set x := (u j a : F) / N
      set E := Real.exp (C₀ * (1 + Real.log |(discr F : ℝ)|))
      have hE : 1 ≤ E := Real.one_le_exp (by positivity)
      have hα : ((u j a - (N : 𝓞 F) * B x : 𝓞 F) : F) = N * (x - B x) := by
        have hx : (N : F) * x = u j a := by simp only [x]; field_simp
        push_cast
        rw [mul_sub, hx]
      have h1 := height_le_log_of_infinite_places (u j a - (N : 𝓞 F) * B x) (c := N * E)
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) hE) fun v => by
          rw [hα, map_mul, InfinitePlace.map_natCast]
          exact mul_le_mul_of_nonneg_left (hB x v) (Nat.cast_nonneg N)
      have h2 := height_div_le_2 ((u j a - (N : 𝓞 F) * B x : 𝓞 F) : F) (N : F)
      rw [hα, mul_div_cancel_left₀ _ lie_103] at h2
      rw [hα] at h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h1
      have h3 := ht_nat_cast_le_log (F := F) N
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C₀) hL]
  · rw [hrange]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i | j, rfl⟩
      · simpa [h_loc_3705] using h_arg_13054 i
      · show ∑ a, Q (Sum.inr j) a • f a ∈ Λ
        rw [h_le_3344]
        exact Λ.sub_mem (h_mem_1334 j) (Λ.sum_mem fun a _ => Λ.smul_mem _ (h_arg_13054 a))
    · intro s hs
      obtain ⟨c, hc⟩ := hΛ s hs
      have hs' : φ c = s := by
        rw [hφ]
        simp_rw [div_eq_mul_inv, mul_comm _ (N : F)⁻¹, ← smul_smul, ← Finset.smul_sum, ← hc, smul_smul,
          inv_mul_cancel₀ lie_103, one_smul]
      set S := Submodule.span (𝓞 F) (Set.range fun x => ∑ a, Q x a • f a)
      have hf : ∀ a, f a ∈ S := fun a => Submodule.subset_span ⟨Sum.inl a, h_loc_3705 a⟩
      have hle : (Λ.comap φ).restrictScalars ℤ ≤ (S.comap φ).restrictScalars ℤ := by
        rw [← hu, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have h := S.add_mem (Submodule.subset_span ⟨Sum.inr j, rfl⟩ : ∑ a, Q (Sum.inr j) a • f a ∈ S)
          (S.sum_mem (t := Finset.univ) fun a _ => S.smul_mem (B ((u j a : F) / N)) (hf a))
        simp only [h_le_3344, eval2_smul_of_is_homogeneous, sub_add_cancel] at h
        exact h
      rw [← hs']
      exact hle (show φ c ∈ Λ from hs' ▸ hs)
  · rw [hrange]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl a, h_loc_3705 a⟩

end w_arith.scalar_extension_condition_1
