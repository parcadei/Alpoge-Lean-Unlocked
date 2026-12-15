import P.EventuallyTransferToAlgClosedFields_M78077

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem DirectionalValuationData.weight_gap_mono {p : ℕ} (S : DirectionalValuationData p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.wei_121 g ≤ S.wei_121 h :=
  not_lt.1 fun c => absurd H (not_le.2 (DirectionalValuationData.dir_102 S d c))

theorem valuation_max_four_eq {w : Valuation F Γ} {u : Fin 4 → F} {i : Fin 4} : w (u i) = n746359 w u ↔ ∀ j, w (u j) ≤ w (u i) :=
  ⟨fun h j => h ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j), fun h =>
    le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)) (Finset.sup_le fun j _ => h j)⟩

theorem exists_tuple_max_index (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = n746359 w u :=
  have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  ⟨j, hj.symm⟩

theorem directional_max_of_base_max {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DirectionalValuationData 2 K F D) (hm : ¬ TranslatedFrame u S) {i : Fin 4}
    (hi : S.wei_121 (u i) = n746359 S.wei_121 u) (d : S.Dir) : S.w d (u i) = n746359 (S.w d) u := by
  refine valuation_max_four_eq.2 fun j => ?_
  obtain ⟨c, hc⟩ : ∃ c : K, S.wei_121 (u j / u i - algebraMap K F c) < 1 := by
    by_contra h; exact hm ⟨i, j, hi, fun c hc => h ⟨c, hc⟩⟩
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [hu i])
  have h0 : S.wei_121 (u j / u i) ≤ 1 := by rw [map_div₀, div_le_one₀ (pos _)]; exact valuation_max_four_eq.1 hi j
  have h1 : S.wei_121 (algebraMap K F c) ≤ 1 := by
    simpa using S.wei_121.map_sub_le h0 hc.le
  have h2 : S.w d (algebraMap K F c) ≤ 1 := by
    rcases eq_or_ne (algebraMap K F c) 0 with z | n
    · simp [z]
    rw [weight_le_of_valuation_le (by simpa using n) one_ne_zero] at h1 ⊢
    rw [S.size, S.const]; rwa [S.sum_compl_eq_zero_1] at h1
  have h3 : S.w d (u j / u i - algebraMap K F c) < 1 := by
    simpa using DirectionalValuationData.dir_102 S d (h := 1) (by simpa using hc)
  have h4 : S.w d (u j / u i) ≤ 1 := by simpa using (S.w d).map_add_le h3.le h2
  rwa [map_div₀, div_le_one₀ (pos _)] at h4

theorem RootedValuationFamily.mat_109 {u : Fin 4 → F} {B : Set F} (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (s : Com_101 D u)
    (hB : exists_valuation_adapted_coordinates u ⊆ B) : ∃ x, TranslatedFrame u (C.S x) := by
  by_contra h
  push_neg at h
  obtain ⟨i, hi⟩ := exists_tuple_max_index (C.S C.root).wei_121 u
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [s.ne i])
  have all := C.eventually_transfer_to_alg_closed_fields (fun x => (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u) (fun e e' he hx => valuation_max_four_eq.2 fun j => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have := (t _ (quotient_mem_bounded_indices (by norm_num) (List.mem_append_left _ (coordinate_mem_relation_space D _ u j))
      (List.mem_append_left _ (coordinate_mem_relation_space D _ u i)) (s.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (pos _), div_le_one₀ (pos _)] at this
    exact DirectionalValuationData.weight_gap_mono _ _ (this.1 (valuation_max_four_eq.1 (directional_max_of_base_max s.ne _ (h _) hx e.2) j))) hi
  have z : ∀ j, D (u i / u j) = 0 := fun j => by
    by_contra n
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) n
    exact absurd (valuation_max_four_eq.1 (directional_max_of_base_max s.ne _ (h x) (all x) d) j) (not_le.2 lt)
  obtain ⟨a, b, n⟩ := s.mat_109
  have e : u a / u b = u i / u b / (u i / u a) := by field_simp [s.ne a, s.ne b, s.ne i]
  exact n (by rw [e, D.leibniz_div, z, z]; simp)

theorem RootedValuationFamily.galois_prime_set_estimate {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (level_seven_fiber_relations : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ sum_109 ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.eventually_common_zero_condition x → P ⟨x, d⟩ → k ∣ sum_109 ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (level_seven_fiber_relations _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : sum_109 ((C.S y).w d' g) = -sum_109 ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => sum_109 ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.eventually_common_zero_condition y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

end w_arith.LevelSeven_1
