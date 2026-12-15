module
public import P.PrimeFamilyCompatibility_M64160

@[expose] public section

namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open AbcStatement_1

theorem double_exp_succ (j x : ℕ) : tower_1 (j + 1) x = 2 ^ tower_1 j x := rfl

theorem tower_monotone (j : ℕ) {x y : ℕ} (h : x ≤ y) : tower_1 j x ≤ tower_1 j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem self_le_tower (j x : ℕ) : x ≤ tower_1 j x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [double_exp_succ]; exact ih.trans Nat.lt_two_pow_self.le

theorem add_le_double_exp_succ (i j x : ℕ) : tower_1 (i + j) x = tower_1 i (tower_1 j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.add_right_comm, double_exp_succ, double_exp_succ, ih]

theorem tower_mono_right {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) : tower_1 i x ≤ tower_1 j y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, add_le_double_exp_succ]
  exact (tower_monotone i hxy).trans (self_le_tower k _)

theorem two_mul_tower_le_tower_succ : ∀ j, 1 ≤ j → ∀ x, 2 * tower_1 j x ≤ tower_1 j (x + 1)
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, x => by rw [double_exp_succ, double_exp_succ]; exact (pow_succ' 2 x).symm.le
  | j + 2, _, x => by
    show 2 * 2 ^ tower_1 (j + 1) x ≤ 2 ^ tower_1 (j + 1) (x + 1)
    rw [← pow_succ']
    have h1 := two_mul_tower_le_tower_succ (j + 1) (by omega) x
    have h2 : 1 ≤ tower_1 (j + 1) x := by
      have := @Nat.one_le_two_pow (tower_1 j x)
      rwa [← double_exp_succ] at this
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem tower_sq_le_succ (j : ℕ) (hj : 2 ≤ j) (x : ℕ) : tower_1 j x ^ 2 ≤ tower_1 j (x + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [double_exp_succ, double_exp_succ, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by have := two_mul_tower_le_tower_succ i (by omega) x; omega)

theorem tower_mul_le (j : ℕ) (hj : 2 ≤ j) {x y z : ℕ} (hy : y ≤ tower_1 j x) (hz : z ≤ tower_1 j x) :
    y * z ≤ tower_1 j (x + 1) :=
  (Nat.mul_le_mul hy hz).trans ((sq _).symm.le.trans (tower_sq_le_succ j hj x))

private theorem tower_growth_bound_1 (d n u g : ℕ) (hu : u = tower_1 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d)) (hg : g = 2000 * u ^ 5) :
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (tower_1 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      tower_1 9 (10 ^ 9 * (n + 1) ^ 2 + d) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * 10 ^ 8 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = tower_1 5 (10 ^ 8 * (g + 1) ^ 3) := ⟨_, rfl⟩
  rw [← ha] at hu
  rw [← hE]
  have ha' : a = 300000000 * (n + 1) ^ 2 + d := by rw [ha]; norm_num
  have hn : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hna : 10 * (n + 1) ≤ a := by omega
  have h_loc_18415 : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  refine le_trans ?_ (tower_monotone 9 (show a + 10 ≤ 10 ^ 9 * (n + 1) ^ 2 + d by rw [h_loc_18415]; omega))
  have h_lt_382 : tower_1 3 1 = 16 := rfl
  have h_le_8562 : 16 ≤ u := by rw [hu, ← h_lt_382]; exact tower_monotone 3 (by omega)
  have h_le_4647 : ∀ y x, y ≤ tower_1 3 x → y ^ 2 ≤ tower_1 3 (x + 1) := fun y x h =>
    (Nat.pow_le_pow_left h 2).trans (tower_sq_le_succ 3 (by norm_num) x)
  have hu2 : u + 2 ≤ tower_1 3 (a + 1) := by
    have := two_mul_tower_le_tower_succ 3 (by norm_num) a
    rw [← hu] at this; omega
  have hc3 : (u + 2) ^ 3 ≤ tower_1 3 (a + 3) := by
    have h4 : ((u + 2) ^ 2) ^ 2 ≤ tower_1 3 (a + 3) := h_le_4647 _ _ (h_le_4647 _ _ hu2)
    calc (u + 2) ^ 3 ≤ ((u + 2) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ tower_1 3 (a + 3) := h4
  have h_le_8244 : g + 1 ≤ tower_1 3 (a + 3) := by
    have h1 : 4096 ≤ u ^ 3 := (by norm_num : 4096 = 16 ^ 3).le.trans (Nat.pow_le_pow_left h_le_8562 3)
    have h2 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ (by omega)
    have h3 : 4096 * u ^ 5 ≤ u ^ 3 * u ^ 5 := Nat.mul_le_mul_right _ h1
    have h4 : ((u ^ 2) ^ 2) ^ 2 ≤ tower_1 3 (a + 3) := h_le_4647 _ _ (h_le_4647 _ _ (h_le_4647 _ _ hu.le))
    have h5 : u ^ 3 * u ^ 5 = ((u ^ 2) ^ 2) ^ 2 := by ring
    rw [hg]; omega
  have hV : 10 ^ 8 * (g + 1) ^ 3 ≤ tower_1 3 (a + 5) := by
    have h1 : 10 ^ 8 ≤ g + 1 := by
      have : 16 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left h_le_8562 5
      have h_loc_9760 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
      have h_loc_2727 : (16 : ℕ) ^ 5 = 1048576 := by norm_num
      rw [h_loc_9760, hg]; omega
    have h2 : 10 ^ 8 * (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 :=
      calc 10 ^ 8 * (g + 1) ^ 3 ≤ (g + 1) * (g + 1) ^ 3 := Nat.mul_le_mul_right _ h1
        _ = ((g + 1) ^ 2) ^ 2 := by ring
    exact h2.trans (h_le_4647 _ _ (h_le_4647 _ _ h_le_8244))
  have h_loc_24171 : E ≤ tower_1 8 (a + 5) := by
    have := add_le_double_exp_succ 5 3 (a + 5)
    rw [hE]; exact (tower_monotone 5 hV).trans this.ge
  have double_block_equiv_1 : E + 2 ≤ tower_1 8 (a + 6) := by
    have h1 : 2 * tower_1 8 (a + 5) ≤ tower_1 8 (a + 6) := two_mul_tower_le_tower_succ 8 (by norm_num) (a + 5)
    have h2 : 2 ≤ tower_1 8 (a + 5) := (by omega : 2 ≤ a + 5).trans (self_le_tower 8 _)
    omega
  have h_le_5170 : g ≤ tower_1 7 (a + 6) := by
    have := tower_mono_right (show 3 ≤ 7 by norm_num) (show a + 3 ≤ a + 6 by omega)
    omega
  have h_le_943 : (E + 2) ^ g ≤ tower_1 8 (a + 7) :=
    calc (E + 2) ^ g ≤ tower_1 8 (a + 6) ^ g := Nat.pow_le_pow_left double_block_equiv_1 g
      _ = 2 ^ (tower_1 7 (a + 6) * g) := by rw [show tower_1 8 (a + 6) = 2 ^ tower_1 7 (a + 6) from rfl, ← pow_mul]
      _ ≤ 2 ^ tower_1 7 (a + 7) := Nat.pow_le_pow_right (by norm_num) (tower_mul_le 7 (by norm_num) le_rfl h_le_5170)
      _ = tower_1 8 (a + 7) := rfl
  have hR : 2 ^ (E + 2) ^ g ≤ tower_1 9 (a + 7) := Nat.pow_le_pow_right (by norm_num) h_le_943
  have hlo_156 : 10 * 2 ^ (E + 2) ^ g ≤ tower_1 9 (a + 8) :=
    tower_mul_le 9 (by norm_num) ((by omega : 10 ≤ a + 7).trans (self_le_tower 9 _)) hR
  have ten_101 : (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ tower_1 9 (a + 9) :=
    calc (10 * 2 ^ (E + 2) ^ g) ^ (10 * (n + 1)) ≤ tower_1 9 (a + 8) ^ (10 * (n + 1)) := Nat.pow_le_pow_left hlo_156 _
      _ = 2 ^ (tower_1 8 (a + 8) * (10 * (n + 1))) := by
          rw [show tower_1 9 (a + 8) = 2 ^ tower_1 8 (a + 8) from rfl, ← pow_mul]
      _ ≤ 2 ^ tower_1 8 (a + 9) := Nat.pow_le_pow_right (by norm_num)
          (tower_mul_le 8 (by norm_num) le_rfl (hna.trans ((by omega : a ≤ a + 8).trans (self_le_tower 8 _))))
      _ = tower_1 9 (a + 9) := rfl
  have h_loc_15793 : 2 ^ (u + 2) ^ 3 ≤ tower_1 9 (a + 9) :=
    (Nat.pow_le_pow_right (by norm_num) hc3).trans (tower_mono_right (show 4 ≤ 9 by norm_num) (by omega))
  exact tower_mul_le 9 (by norm_num) h_loc_15793 ten_101

private theorem tower_pow_le (h d n : ℕ) (hh : 2 ≤ h) :
    (2 * tower_1 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
      tower_1 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  have hpos : 0 < h ^ 2 * (n + 1) := Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n)
  rw [Nat.sub_add_cancel hpos, show 10 ^ 9 * (h ^ 2 * (n + 1)) ^ 2 + d = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d by ring]
  obtain ⟨c, hc⟩ : ∃ c, c = 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d := ⟨_, rfl⟩
  rw [← hc]
  have h_loc_6867 : h + 1 ≤ c := by
    have h1 : h ^ 4 ≤ h ^ 4 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : h ≤ h ^ 4 := Nat.le_self_pow (by norm_num) h
    rw [hc]; nlinarith
  have h_loc_16353 : h + 1 ≤ tower_1 8 c := h_loc_6867.trans (self_le_tower 8 c)
  rw [show tower_1 9 c = 2 ^ tower_1 8 c from rfl, show tower_1 9 (c + 1) = 2 ^ tower_1 8 (c + 1) from rfl, ← pow_succ',
    ← pow_mul]
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
    (Nat.pow_le_pow_right (by norm_num) (tower_sq_le_succ 8 (by norm_num) c))
  nlinarith [Nat.mul_le_mul_left (tower_1 8 c) h_loc_16353]

theorem prime_family_compatibility_holds : PrimeFamilyCompatibility :=
  ⟨fun j _ _ h => tower_monotone j h, self_le_tower, tower_growth_bound_1, tower_pow_le⟩

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
