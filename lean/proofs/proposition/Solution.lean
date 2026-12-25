import Target

private def c4c1b_c (x r : ℕ) : ℕ :=
  let b := (r - 1) / x
  let j := (r - 1) % x
  if b = 0 then j % 2
  else if b = 1 then 2 + j % 2
  else if b = 2 then if j = 0 then 1 else 4 + (1 - j % 2)
  else if b = 3 then 2 + (1 - j % 2)
  else if b = 4 then 4 + j % 2
  else 6 + j % 2

private def c4c1b_f (x n : ℕ) : ℕ :=
  8 * ((n - 1) / (6 * x)) + c4c1b_c x ((n - 1) % (6 * x) + 1)

private def c4c1b_flip (x r : ℕ) : ℕ :=
  if 2 * x < r ∧ r ≤ 4 * x then 1 else 0

private lemma c4c1b_c_lt_eight (x r : ℕ) : c4c1b_c x r < 8 := by
  unfold c4c1b_c
  dsimp only
  split_ifs <;> omega

private lemma c4c1b_f_div_eight (x n : ℕ) : c4c1b_f x n / 8 = (n - 1) / (6 * x) := by
  unfold c4c1b_f
  have hc := c4c1b_c_lt_eight x ((n - 1) % (6 * x) + 1)
  omega

private lemma c4c1b_f_mod_eight (x n : ℕ) :
    c4c1b_f x n % 8 = c4c1b_c x ((n - 1) % (6 * x) + 1) := by
  unfold c4c1b_f
  have hc := c4c1b_c_lt_eight x ((n - 1) % (6 * x) + 1)
  omega

private lemma c4c1b_f_eq_c (x r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 6 * x) :
    c4c1b_f x r = c4c1b_c x r := by
  unfold c4c1b_f
  have h1 : (r - 1) / (6 * x) = 0 := Nat.div_eq_of_lt (by omega)
  have h2 : (r - 1) % (6 * x) = r - 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  have h3 : r - 1 + 1 = r := by omega
  rw [h3]
  omega

private lemma c4c1b_f_shift (x q n : ℕ) (hx : 0 < x) (hn : 1 ≤ n) :
    c4c1b_f x (6 * x * q + n) = 8 * q + c4c1b_f x n := by
  unfold c4c1b_f
  have hsub : 6 * x * q + n - 1 = (n - 1) + (6 * x) * q := by omega
  rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left]
  omega

private lemma c4c1b_c_block0 (x r : ℕ) (hx : 0 < x) (hr1 : 1 ≤ r) (hr2 : r ≤ x) :
    c4c1b_c x r = (r - 1) % 2 := by
  unfold c4c1b_c
  dsimp only
  have hb : (r - 1) / x = 0 := Nat.div_eq_of_lt (by omega)
  have hj : (r - 1) % x = r - 1 := Nat.mod_eq_of_lt (by omega)
  rw [hb, hj]
  simp

private lemma c4c1b_c_block1 (x r : ℕ) (hxe : Even x) (hx : 0 < x)
    (hr1 : x < r) (hr2 : r ≤ 2 * x) :
    c4c1b_c x r = 2 + (r - 1) % 2 := by
  rcases hxe with ⟨m, rfl⟩
  unfold c4c1b_c
  dsimp only
  have hsplit : r - 1 = (m + m) * 1 + (r - 1 - (m + m)) := by omega
  have hb : (r - 1) / (m + m) = 1 := by
    rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  have hj : (r - 1) % (m + m) = r - 1 - (m + m) := by
    have hdm := Nat.div_add_mod (r - 1) (m + m)
    rw [hb] at hdm
    omega
  rw [hb, hj]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  omega

private lemma c4c1b_c_block2_zero (x : ℕ) (hx : 0 < x) :
    c4c1b_c x (2 * x + 1) = 1 := by
  unfold c4c1b_c
  dsimp only
  have hb : (2 * x + 1 - 1) / x = 2 := by
    have : 2 * x + 1 - 1 = 2 * x := by omega
    rw [this, Nat.mul_div_left 2 hx]
  have hj : (2 * x + 1 - 1) % x = 0 := by
    have : 2 * x + 1 - 1 = 2 * x := by omega
    rw [this, Nat.mul_mod_left]
  rw [hb, hj]
  simp

private lemma c4c1b_c_block2_pos (x r : ℕ) (hxe : Even x) (hx : 0 < x)
    (hr1 : 2 * x + 1 < r) (hr2 : r ≤ 3 * x) :
    c4c1b_c x r = 4 + (1 - (r - 1) % 2) := by
  rcases hxe with ⟨m, rfl⟩
  unfold c4c1b_c
  dsimp only
  have hsplit : r - 1 = (m + m) * 2 + (r - 1 - 2 * (m + m)) := by omega
  have hb : (r - 1) / (m + m) = 2 := by
    rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  have hj : (r - 1) % (m + m) = r - 1 - 2 * (m + m) := by
    have hdm := Nat.div_add_mod (r - 1) (m + m)
    rw [hb] at hdm
    omega
  have hjne : r - 1 - 2 * (m + m) ≠ 0 := by omega
  rw [hb, hj]
  simp only [hjne, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
  omega

private lemma c4c1b_c_block3 (x r : ℕ) (hxe : Even x) (hx : 0 < x)
    (hr1 : 3 * x < r) (hr2 : r ≤ 4 * x) :
    c4c1b_c x r = 2 + (1 - (r - 1) % 2) := by
  rcases hxe with ⟨m, rfl⟩
  unfold c4c1b_c
  dsimp only
  have hsplit : r - 1 = (m + m) * 3 + (r - 1 - 3 * (m + m)) := by omega
  have hb : (r - 1) / (m + m) = 3 := by
    rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  have hj : (r - 1) % (m + m) = r - 1 - 3 * (m + m) := by
    have hdm := Nat.div_add_mod (r - 1) (m + m)
    rw [hb] at hdm
    omega
  rw [hb, hj]
  simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
  omega

private lemma c4c1b_c_block4 (x r : ℕ) (hxe : Even x) (hx : 0 < x)
    (hr1 : 4 * x < r) (hr2 : r ≤ 5 * x) :
    c4c1b_c x r = 4 + (r - 1) % 2 := by
  rcases hxe with ⟨m, rfl⟩
  unfold c4c1b_c
  dsimp only
  have hsplit : r - 1 = (m + m) * 4 + (r - 1 - 4 * (m + m)) := by omega
  have hb : (r - 1) / (m + m) = 4 := by
    rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  have hj : (r - 1) % (m + m) = r - 1 - 4 * (m + m) := by
    have hdm := Nat.div_add_mod (r - 1) (m + m)
    rw [hb] at hdm
    omega
  rw [hb, hj]
  simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
  omega

private lemma c4c1b_c_block5 (x r : ℕ) (hxe : Even x) (hx : 0 < x)
    (hr1 : 5 * x < r) (hr2 : r ≤ 6 * x) :
    c4c1b_c x r = 6 + (r - 1) % 2 := by
  rcases hxe with ⟨m, rfl⟩
  unfold c4c1b_c
  dsimp only
  have hsplit : r - 1 = (m + m) * 5 + (r - 1 - 5 * (m + m)) := by omega
  have hb : (r - 1) / (m + m) = 5 := by
    rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  have hj : (r - 1) % (m + m) = r - 1 - 5 * (m + m) := by
    have hdm := Nat.div_add_mod (r - 1) (m + m)
    rw [hb] at hdm
    omega
  rw [hb, hj]
  simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
  omega

private lemma c4c1b_c_mod_two (x r : ℕ) (hxe : Even x) (hx4 : 4 ≤ x)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 6 * x) :
    c4c1b_c x r % 2 = ((r - 1) + c4c1b_flip x r) % 2 := by
  have hx : 0 < x := by omega
  unfold c4c1b_flip
  by_cases h0 : r ≤ x
  · rw [c4c1b_c_block0 x r hx hr1 h0, if_neg (by omega)]; omega
  · by_cases h1 : r ≤ 2 * x
    · rw [c4c1b_c_block1 x r hxe hx (by omega) h1, if_neg (by omega)]; omega
    · by_cases h2z : r = 2 * x + 1
      · subst h2z
        rw [c4c1b_c_block2_zero x hx, if_pos (by omega)]
        rcases hxe with ⟨m, rfl⟩
        omega
      · by_cases h2 : r ≤ 3 * x
        · rw [c4c1b_c_block2_pos x r hxe hx (by omega) h2, if_pos (by omega)]; omega
        · by_cases h3 : r ≤ 4 * x
          · rw [c4c1b_c_block3 x r hxe hx (by omega) h3, if_pos (by omega)]; omega
          · by_cases h4 : r ≤ 5 * x
            · rw [c4c1b_c_block4 x r hxe hx (by omega) h4, if_neg (by omega)]; omega
            · rw [c4c1b_c_block5 x r hxe hx (by omega) hr2, if_neg (by omega)]; omega

private lemma c4c1b_xor_div_two (a b : ℕ) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  rw [show (a ^^^ b) / 2 = (a ^^^ b) >>> 1 from (Nat.shiftRight_eq_div_pow _ 1).symm,
      show a / 2 = a >>> 1 from (Nat.shiftRight_eq_div_pow _ 1).symm,
      show b / 2 = b >>> 1 from (Nat.shiftRight_eq_div_pow _ 1).symm,
      Nat.shiftRight_xor_distrib]

private lemma c4c1b_xor_div_eight (a b : ℕ) : (a ^^^ b) / 8 = (a / 8) ^^^ (b / 8) := by
  rw [show (a ^^^ b) / 8 = (a ^^^ b) >>> 3 from (Nat.shiftRight_eq_div_pow _ 3).symm,
      show a / 8 = a >>> 3 from (Nat.shiftRight_eq_div_pow _ 3).symm,
      show b / 8 = b >>> 3 from (Nat.shiftRight_eq_div_pow _ 3).symm,
      Nat.shiftRight_xor_distrib]

private lemma c4c1b_xor_mod_two (a b : ℕ) : (a ^^^ b) % 2 = (a + b) % 2 := by
  have h := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
  have ha : a % 2 < 2 := Nat.mod_lt a (by omega)
  have hb : b % 2 < 2 := Nat.mod_lt b (by omega)
  rw [show (2 : ℕ) ^ 1 = 2 by rfl] at h
  rw [h]
  have h00 : (0 : ℕ) ^^^ 0 = 0 := rfl
  have h01 : (0 : ℕ) ^^^ 1 = 1 := rfl
  have h10 : (1 : ℕ) ^^^ 0 = 1 := rfl
  have h11 : (1 : ℕ) ^^^ 1 = 0 := rfl
  interval_cases h1 : a % 2 <;> interval_cases h2 : b % 2 <;>
    simp only [h00, h01, h10, h11] <;> omega

private lemma c4c1b_xor_mod_eight (a b : ℕ) : (a ^^^ b) % 8 = (a % 8) ^^^ (b % 8) := by
  simpa using (Nat.xor_mod_two_pow (a := a) (b := b) (n := 3))

private lemma c4c1b_xor_le_add (a b : ℕ) : a ^^^ b ≤ a + b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha]
    · have hd : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have h1 := ih (a / 2) hd (b / 2)
      have hdiv := c4c1b_xor_div_two a b
      have hmod := c4c1b_xor_mod_two a b
      omega

private lemma c4c1b_xor_lt_two_pow (k a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k := by
  have h := Nat.xor_mod_two_pow (a := a) (b := b) (n := k)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  rw [← h]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

private lemma c4c1b_xor_eight_add (a b c d : ℕ) (hb : b < 8) (hd : d < 8) :
    (8 * a + b) ^^^ (8 * c + d) = 8 * (a ^^^ c) + (b ^^^ d) := by
  have hdiv := c4c1b_xor_div_eight (8 * a + b) (8 * c + d)
  have hmod := c4c1b_xor_mod_eight (8 * a + b) (8 * c + d)
  have h1 : (8 * a + b) / 8 = a := by omega
  have h2 : (8 * c + d) / 8 = c := by omega
  have h3 : (8 * a + b) % 8 = b := by omega
  have h4 : (8 * c + d) % 8 = d := by omega
  rw [h1, h2] at hdiv
  rw [h3, h4] at hmod
  have hlt : b ^^^ d < 8 := c4c1b_xor_lt_two_pow 3 b d hb hd
  omega

private lemma c4c1b_foldr_div_eight (l : List ℕ) :
    (l.foldr Nat.xor 0) / 8 = (l.map (· / 8)).foldr Nat.xor 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, List.map_cons]
    change (a ^^^ t.foldr Nat.xor 0) / 8 = (a / 8) ^^^ ((t.map (· / 8)).foldr Nat.xor 0)
    rw [c4c1b_xor_div_eight, ih]

private lemma c4c1b_foldr_mod_eight (l : List ℕ) :
    (l.foldr Nat.xor 0) % 8 = (l.map (· % 8)).foldr Nat.xor 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, List.map_cons]
    change (a ^^^ t.foldr Nat.xor 0) % 8 = (a % 8) ^^^ ((t.map (· % 8)).foldr Nat.xor 0)
    rw [c4c1b_xor_mod_eight, ih]

private lemma c4c1b_foldr_mod_two (l : List ℕ) :
    (l.foldr Nat.xor 0) % 2 = l.sum % 2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, List.sum_cons]
    change (a ^^^ t.foldr Nat.xor 0) % 2 = (a + t.sum) % 2
    rw [c4c1b_xor_mod_two]
    omega

private lemma c4c1b_foldr_le_sum (l : List ℕ) :
    l.foldr Nat.xor 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.sum_cons]
    exact le_trans (c4c1b_xor_le_add a _) (Nat.add_le_add_left ih a)

private lemma c4c1b_foldr_lt_two_pow (k : ℕ) (l : List ℕ) (h : ∀ a ∈ l, a < 2 ^ k) :
    l.foldr Nat.xor 0 < 2 ^ k := by
  induction l with
  | nil => exact Nat.two_pow_pos k
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact c4c1b_xor_lt_two_pow k a _ (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private lemma c4c1b_foldr_bit1_exists (l : List ℕ)
    (h : (l.foldr Nat.xor 0 / 2) % 2 = 1) :
    ∃ a ∈ l, (a / 2) % 2 = 1 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons] at h
    change ((a ^^^ t.foldr Nat.xor 0) / 2) % 2 = 1 at h
    rw [c4c1b_xor_div_two, c4c1b_xor_mod_two] at h
    by_cases ha : (a / 2) % 2 = 1
    · exact ⟨a, by simp, ha⟩
    · have ht : (t.foldr Nat.xor 0 / 2) % 2 = 1 := by omega
      rcases ih ht with ⟨b, hb, hbt⟩
      exact ⟨b, by simp [hb], hbt⟩

private lemma c4c1b_sum_ofFn {m : ℕ} (g : Fin m → ℕ) :
    (List.ofFn g).sum = (Finset.univ : Finset (Fin m)).sum g := by
  rw [Fin.sum_univ_def, ← List.ofFn_eq_map]

private lemma c4c1b_mem_ofFn_exists {m : ℕ} {g : Fin m → ℕ} {a : ℕ}
    (h : a ∈ List.ofFn g) : ∃ i : Fin m, g i = a := by
  rw [List.mem_ofFn] at h
  rcases h with ⟨i, rfl⟩
  exact ⟨i, rfl⟩

private lemma c4c1b_flip_le_one (x r : ℕ) : c4c1b_flip x r ≤ 1 := by
  unfold c4c1b_flip
  split_ifs <;> omega

private lemma c4c1b_no_hit_d1 (x r0 r1 r : ℕ) (hxe : Even x) (hx4 : 4 ≤ x)
    (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hsum : r0 + r1 = r) (hr : r ≤ 6 * x) :
    c4c1b_c x r0 ^^^ c4c1b_c x r1 ≠ c4c1b_c x r := by
  intro heq
  have hx : 0 < x := by omega
  have hfr_le : c4c1b_flip x r ≤ 1 := c4c1b_flip_le_one x r
  have hpar : (c4c1b_c x r0 ^^^ c4c1b_c x r1) % 2 = c4c1b_c x r % 2 := by rw [heq]
  rw [c4c1b_xor_mod_two,
      show (c4c1b_c x r0 + c4c1b_c x r1) % 2 = (c4c1b_c x r0 % 2 + c4c1b_c x r1 % 2) % 2 by omega,
      c4c1b_c_mod_two x r0 hxe hx4 hr0 (by omega),
      c4c1b_c_mod_two x r1 hxe hx4 hr1 (by omega),
      c4c1b_c_mod_two x r hxe hx4 (by omega) hr] at hpar
  have hflip_ne : (c4c1b_flip x r0 + c4c1b_flip x r1) % 2 ≠ c4c1b_flip x r := by
    have hf0 := c4c1b_flip_le_one x r0
    have hf1 := c4c1b_flip_le_one x r1
    omega
  by_cases h0_b0 : r0 ≤ x
  · have hc0 := c4c1b_c_block0 x r0 hx hr0 h0_b0
    have hf0 : c4c1b_flip x r0 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
    by_cases h1_b0 : r1 ≤ x
    · have hf1 : c4c1b_flip x r1 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
      have hfr : c4c1b_flip x r = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
      omega
    · by_cases h1_b1 : r1 ≤ 2 * x
      · have hc1 := c4c1b_c_block1 x r1 hxe hx (by omega) h1_b1
        have hf1 : c4c1b_flip x r1 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
        have hfr : c4c1b_flip x r = 1 := by omega
        have hr_gt : 2 * x < r := by unfold c4c1b_flip at hfr; split_ifs at hfr <;> omega
        by_cases hr2x1 : r = 2 * x + 1
        · have hcr : c4c1b_c x r = 1 := by rw [hr2x1]; exact c4c1b_c_block2_zero x hx
          rw [hc0, hc1, hcr] at heq
          have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;> simp at heq
        · have hcr := c4c1b_c_block2_pos x r hxe hx (by omega) (by omega)
          rw [hc0, hc1, hcr] at heq
          have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
            interval_cases ((r - 1) % 2) <;> simp at heq
      · by_cases h1_b2 : r1 ≤ 3 * x
        · have hf1 : c4c1b_flip x r1 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
          have hfr : c4c1b_flip x r = 0 := by omega
          unfold c4c1b_flip at hfr
          split_ifs at hfr <;> omega
        · by_cases h1_b3 : r1 ≤ 4 * x
          · have hc1 := c4c1b_c_block3 x r1 hxe hx (by omega) h1_b3
            have hf1 : c4c1b_flip x r1 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
            have hfr : c4c1b_flip x r = 0 := by omega
            have hr_gt : 4 * x < r := by unfold c4c1b_flip at hfr; split_ifs at hfr <;> omega
            have hcr := c4c1b_c_block4 x r hxe hx hr_gt (by omega)
            rw [hc0, hc1, hcr] at heq
            have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
              interval_cases ((r - 1) % 2) <;> simp at heq
          · have hf1 : c4c1b_flip x r1 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
            have hfr : c4c1b_flip x r = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
            omega
  · by_cases h1_b0 : r1 ≤ x
    · have hc1 := c4c1b_c_block0 x r1 hx hr1 h1_b0
      have hf1 : c4c1b_flip x r1 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
      by_cases h0_b1 : r0 ≤ 2 * x
      · have hc0 := c4c1b_c_block1 x r0 hxe hx (by omega) h0_b1
        have hf0 : c4c1b_flip x r0 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
        have hfr : c4c1b_flip x r = 1 := by omega
        have hr_gt : 2 * x < r := by unfold c4c1b_flip at hfr; split_ifs at hfr <;> omega
        by_cases hr2x1 : r = 2 * x + 1
        · have hcr : c4c1b_c x r = 1 := by rw [hr2x1]; exact c4c1b_c_block2_zero x hx
          rw [hc0, hc1, hcr] at heq
          have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;> simp at heq
        · have hcr := c4c1b_c_block2_pos x r hxe hx (by omega) (by omega)
          rw [hc0, hc1, hcr] at heq
          have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
          interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
            interval_cases ((r - 1) % 2) <;> simp at heq
      · by_cases h0_b2 : r0 ≤ 3 * x
        · have hf0 : c4c1b_flip x r0 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
          have hfr : c4c1b_flip x r = 0 := by omega
          unfold c4c1b_flip at hfr
          split_ifs at hfr <;> omega
        · by_cases h0_b3 : r0 ≤ 4 * x
          · have hc0 := c4c1b_c_block3 x r0 hxe hx (by omega) h0_b3
            have hf0 : c4c1b_flip x r0 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
            have hfr : c4c1b_flip x r = 0 := by omega
            have hr_gt : 4 * x < r := by unfold c4c1b_flip at hfr; split_ifs at hfr <;> omega
            have hcr := c4c1b_c_block4 x r hxe hx hr_gt (by omega)
            rw [hc0, hc1, hcr] at heq
            have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
              interval_cases ((r - 1) % 2) <;> simp at heq
          · have hf0 : c4c1b_flip x r0 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
            have hfr : c4c1b_flip x r = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
            omega
    · by_cases h0_b1 : r0 ≤ 2 * x
      · have hc0 := c4c1b_c_block1 x r0 hxe hx (by omega) h0_b1
        have hf0 : c4c1b_flip x r0 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
        by_cases h1_b1 : r1 ≤ 2 * x
        · have hc1 := c4c1b_c_block1 x r1 hxe hx (by omega) h1_b1
          have hf1 : c4c1b_flip x r1 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
          have hfr : c4c1b_flip x r = 1 := by omega
          have hr_le : r ≤ 4 * x := by omega
          by_cases hr_b2 : r ≤ 3 * x
          · have hcr := c4c1b_c_block2_pos x r hxe hx (by omega) hr_b2
            rw [hc0, hc1, hcr] at heq
            have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
              interval_cases ((r - 1) % 2) <;> simp at heq
          · have hcr := c4c1b_c_block3 x r hxe hx (by omega) hr_le
            rw [hc0, hc1, hcr] at heq
            have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
            interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
              interval_cases ((r - 1) % 2) <;> simp at heq
        · by_cases h1_b2 : r1 ≤ 3 * x
          · have hf1 : c4c1b_flip x r1 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
            have hfr : c4c1b_flip x r = 0 := by omega
            have hr_gt : 4 * x < r := by unfold c4c1b_flip at hfr; split_ifs at hfr <;> omega
            have hcr := c4c1b_c_block4 x r hxe hx hr_gt (by omega)
            by_cases h1z : r1 = 2 * x + 1
            · have hc1 : c4c1b_c x r1 = 1 := by rw [h1z]; exact c4c1b_c_block2_zero x hx
              rw [hc0, hc1, hcr] at heq
              have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              interval_cases ((r0 - 1) % 2) <;> interval_cases ((r - 1) % 2) <;> simp at heq
            · have hc1 := c4c1b_c_block2_pos x r1 hxe hx (by omega) h1_b2
              rw [hc0, hc1, hcr] at heq
              have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
                interval_cases ((r - 1) % 2) <;> simp at heq
          · by_cases h1_b3 : r1 ≤ 4 * x
            · have hc1 := c4c1b_c_block3 x r1 hxe hx (by omega) h1_b3
              have hf1 : c4c1b_flip x r1 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
              by_cases hr_b4 : r ≤ 5 * x
              · have hcr := c4c1b_c_block4 x r hxe hx (by omega) hr_b4
                rw [hc0, hc1, hcr] at heq
                have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
                  interval_cases ((r - 1) % 2) <;> simp at heq
              · have hcr := c4c1b_c_block5 x r hxe hx (by omega) hr
                rw [hc0, hc1, hcr] at heq
                have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
                  interval_cases ((r - 1) % 2) <;> simp at heq
            · have hf1 : c4c1b_flip x r1 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
              have hfr : c4c1b_flip x r = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
              omega
      · by_cases h1_b1 : r1 ≤ 2 * x
        · have hc1 := c4c1b_c_block1 x r1 hxe hx (by omega) h1_b1
          have hf1 : c4c1b_flip x r1 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
          by_cases h0_b2 : r0 ≤ 3 * x
          · have hf0 : c4c1b_flip x r0 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
            have hfr : c4c1b_flip x r = 0 := by omega
            have hr_gt : 4 * x < r := by unfold c4c1b_flip at hfr; split_ifs at hfr <;> omega
            have hcr := c4c1b_c_block4 x r hxe hx hr_gt (by omega)
            by_cases h0z : r0 = 2 * x + 1
            · have hc0 : c4c1b_c x r0 = 1 := by rw [h0z]; exact c4c1b_c_block2_zero x hx
              rw [hc0, hc1, hcr] at heq
              have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              interval_cases ((r1 - 1) % 2) <;> interval_cases ((r - 1) % 2) <;> simp at heq
            · have hc0 := c4c1b_c_block2_pos x r0 hxe hx (by omega) h0_b2
              rw [hc0, hc1, hcr] at heq
              have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
              interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
                interval_cases ((r - 1) % 2) <;> simp at heq
          · by_cases h0_b3 : r0 ≤ 4 * x
            · have hc0 := c4c1b_c_block3 x r0 hxe hx (by omega) h0_b3
              have hf0 : c4c1b_flip x r0 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
              by_cases hr_b4 : r ≤ 5 * x
              · have hcr := c4c1b_c_block4 x r hxe hx (by omega) hr_b4
                rw [hc0, hc1, hcr] at heq
                have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
                  interval_cases ((r - 1) % 2) <;> simp at heq
              · have hcr := c4c1b_c_block5 x r hxe hx (by omega) hr
                rw [hc0, hc1, hcr] at heq
                have : (r0 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                have : (r1 - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                have : (r - 1) % 2 < 2 := Nat.mod_lt _ (by omega)
                interval_cases ((r0 - 1) % 2) <;> interval_cases ((r1 - 1) % 2) <;>
                  interval_cases ((r - 1) % 2) <;> simp at heq
            · have hf0 : c4c1b_flip x r0 = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
              have hfr : c4c1b_flip x r = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
              omega
        · have hf0 : c4c1b_flip x r0 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
          have hf1 : c4c1b_flip x r1 = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
          have hfr : c4c1b_flip x r = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
          omega

private lemma c4c1b_c_ge2_imp (x r : ℕ) (hx : 0 < x) (hr1 : 1 ≤ r)
    (h : 2 ≤ c4c1b_c x r) : x + 1 ≤ r := by
  by_contra hlt
  have := c4c1b_c_block0 x r hx hr1 (by omega)
  omega

private lemma c4c1b_c_ge4_imp (x r : ℕ) (hxe : Even x) (hx : 0 < x) (hr1 : 1 ≤ r)
    (h : 4 ≤ c4c1b_c x r) : 2 * x + 2 ≤ r := by
  by_contra hlt
  by_cases h0 : r ≤ x
  · have := c4c1b_c_block0 x r hx hr1 h0; omega
  · by_cases h1 : r ≤ 2 * x
    · have := c4c1b_c_block1 x r hxe hx (by omega) h1; omega
    · have h2 : r = 2 * x + 1 := by omega
      rw [h2] at h
      have := c4c1b_c_block2_zero x hx
      omega

private lemma c4c1b_c_ge6_imp (x r : ℕ) (hxe : Even x) (hx : 0 < x) (hr1 : 1 ≤ r)
    (h : 6 ≤ c4c1b_c x r) : 5 * x + 1 ≤ r := by
  by_contra hlt
  by_cases h0 : r ≤ x
  · have := c4c1b_c_block0 x r hx hr1 h0; omega
  · by_cases h1 : r ≤ 2 * x
    · have := c4c1b_c_block1 x r hxe hx (by omega) h1; omega
    · by_cases h2z : r = 2 * x + 1
      · rw [h2z] at h; have := c4c1b_c_block2_zero x hx; omega
      · by_cases h2 : r ≤ 3 * x
        · have := c4c1b_c_block2_pos x r hxe hx (by omega) h2; omega
        · by_cases h3 : r ≤ 4 * x
          · have := c4c1b_c_block3 x r hxe hx (by omega) h3; omega
          · have := c4c1b_c_block4 x r hxe hx (by omega) (by omega); omega

private lemma c4c1b_sum_ge_one_part {m : ℕ} (g : Fin m → ℕ) (hpos : ∀ i, 1 ≤ g i)
    (i0 : Fin m) : g i0 + (m - 1) ≤ (Finset.univ : Finset (Fin m)).sum g := by
  have h1 : (Finset.univ : Finset (Fin m)).sum g =
      g i0 + (Finset.univ.erase i0).sum g := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have h2 : (Finset.univ.erase i0).card ≤ (Finset.univ.erase i0).sum g := by
    calc (Finset.univ.erase i0).card
        = (Finset.univ.erase i0).sum (fun _ => 1) := by simp
      _ ≤ (Finset.univ.erase i0).sum g := Finset.sum_le_sum (fun i _ => hpos i)
  have hcard : (Finset.univ.erase i0).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  omega

private lemma c4c1b_sum_ge_two_parts {m : ℕ} (g : Fin m → ℕ) (hpos : ∀ i, 1 ≤ g i)
    (i0 i1 : Fin m) (hne : i0 ≠ i1) :
    g i0 + g i1 + (m - 2) ≤ (Finset.univ : Finset (Fin m)).sum g := by
  have h1 : (Finset.univ : Finset (Fin m)).sum g =
      g i0 + (Finset.univ.erase i0).sum g := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
  have h2 : (Finset.univ.erase i0).sum g =
      g i1 + ((Finset.univ.erase i0).erase i1).sum g := by
    rw [Finset.add_sum_erase _ _ hmem1]
  have h3 : ((Finset.univ.erase i0).erase i1).card ≤
      ((Finset.univ.erase i0).erase i1).sum g := by
    calc ((Finset.univ.erase i0).erase i1).card
        = ((Finset.univ.erase i0).erase i1).sum (fun _ => 1) := by simp
      _ ≤ ((Finset.univ.erase i0).erase i1).sum g := Finset.sum_le_sum (fun i _ => hpos i)
  have hcard : ((Finset.univ.erase i0).erase i1).card = m - 2 := by
    rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
    omega
  omega

private lemma c4c1b_sum_ge_three_parts {m : ℕ} (g : Fin m → ℕ) (hpos : ∀ i, 1 ≤ g i)
    (i0 i1 i2 : Fin m) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    g i0 + g i1 + g i2 + (m - 3) ≤ (Finset.univ : Finset (Fin m)).sum g := by
  have h1 : (Finset.univ : Finset (Fin m)).sum g =
      g i0 + (Finset.univ.erase i0).sum g := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  have h2 : (Finset.univ.erase i0).sum g =
      g i1 + ((Finset.univ.erase i0).erase i1).sum g := by
    rw [Finset.add_sum_erase _ _ hmem1]
  have hmem2 : i2 ∈ (Finset.univ.erase i0).erase i1 :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩⟩
  have h3 : ((Finset.univ.erase i0).erase i1).sum g =
      g i2 + (((Finset.univ.erase i0).erase i1).erase i2).sum g := by
    rw [Finset.add_sum_erase _ _ hmem2]
  have h4 : (((Finset.univ.erase i0).erase i1).erase i2).card ≤
      (((Finset.univ.erase i0).erase i1).erase i2).sum g := by
    calc (((Finset.univ.erase i0).erase i1).erase i2).card
        = (((Finset.univ.erase i0).erase i1).erase i2).sum (fun _ => 1) := by simp
      _ ≤ (((Finset.univ.erase i0).erase i1).erase i2).sum g :=
          Finset.sum_le_sum (fun i _ => hpos i)
  have hcard : (((Finset.univ.erase i0).erase i1).erase i2).card = m - 3 := by
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  omega

private lemma c4c1b_no_hit_even (x d r : ℕ) (hxe : Even x) (hx4 : 4 ≤ x)
    (hde : Even d) (hdx : x ≤ d) (rs : Fin (d + 1) → ℕ)
    (hrs1 : ∀ i, 1 ≤ rs i) (hsum : (Finset.univ : Finset (Fin (d + 1))).sum rs = r)
    (hr : r ≤ 6 * x) :
    (List.ofFn fun i => c4c1b_c x (rs i)).foldr Nat.xor 0 ≠ c4c1b_c x r := by
  intro heq
  have hx : 0 < x := by omega
  have hsum_lb : d + 1 ≤ r := by
    calc d + 1 = (Finset.univ : Finset (Fin (d + 1))).sum (fun _ => 1) := by simp
      _ ≤ (Finset.univ : Finset (Fin (d + 1))).sum rs := Finset.sum_le_sum (fun i _ => hrs1 i)
      _ = r := hsum
  have hrs_le : ∀ i, rs i ≤ 6 * x := fun i => by
    have := c4c1b_sum_ge_one_part rs hrs1 i
    omega
  have hflip_eq : ((Finset.univ : Finset (Fin (d + 1))).sum (fun i => c4c1b_flip x (rs i))) % 2 =
      c4c1b_flip x r := by
    have hp : ((List.ofFn fun i => c4c1b_c x (rs i)).foldr Nat.xor 0) % 2 = c4c1b_c x r % 2 := by
      rw [heq]
    rw [c4c1b_foldr_mod_two, c4c1b_sum_ofFn, c4c1b_c_mod_two x r hxe hx4 (by omega) hr] at hp
    have hsum_mod :
        ((Finset.univ : Finset (Fin (d + 1))).sum (fun i => c4c1b_c x (rs i))) % 2 =
        ((Finset.univ : Finset (Fin (d + 1))).sum (fun i => (rs i - 1) + c4c1b_flip x (rs i))) % 2 := by
      have hcongr : ∀ s : Finset (Fin (d + 1)),
          (s.sum (fun i => c4c1b_c x (rs i))) % 2 =
          (s.sum (fun i => (rs i - 1) + c4c1b_flip x (rs i))) % 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hca := c4c1b_c_mod_two x (rs a) hxe hx4 (hrs1 a) (hrs_le a)
          omega
      exact hcongr Finset.univ
    rw [hsum_mod, Finset.sum_add_distrib] at hp
    have hsub : (Finset.univ : Finset (Fin (d + 1))).sum (fun i => rs i - 1) = r - (d + 1) := by
      have h1 : (Finset.univ : Finset (Fin (d + 1))).sum (fun i => rs i - 1) + (d + 1) =
          (Finset.univ : Finset (Fin (d + 1))).sum rs := by
        have : (Finset.univ : Finset (Fin (d + 1))).sum (fun i => (rs i - 1) + 1) =
            (Finset.univ : Finset (Fin (d + 1))).sum rs :=
          Finset.sum_congr rfl (fun i _ => by have := hrs1 i; omega)
        rw [Finset.sum_add_distrib] at this
        simpa using this
      omega
    rw [hsub] at hp
    rcases hde with ⟨k, rfl⟩
    unfold c4c1b_flip at hp ⊢
    split_ifs at hp ⊢ <;> omega
  by_cases hr0 : r ≤ x
  · omega
  · by_cases hr1 : r ≤ 2 * x
    · have hcr := c4c1b_c_block1 x r hxe hx (by omega) hr1
      have hlt2 : ∀ a ∈ List.ofFn (fun i => c4c1b_c x (rs i)), a < 2 ^ 1 := by
        intro a ha
        rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
        have hri : rs i ≤ x := by
          have := c4c1b_sum_ge_one_part rs hrs1 i
          omega
        have := c4c1b_c_block0 x (rs i) hx (hrs1 i) hri
        omega
      have hlt := c4c1b_foldr_lt_two_pow 1 _ hlt2
      omega
    · by_cases hr2z : r = 2 * x + 1
      · have hfr : c4c1b_flip x r = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
        rw [hfr] at hflip_eq
        have hex : ∃ i : Fin (d + 1), c4c1b_flip x (rs i) = 1 := by
          by_contra hall
          push_neg at hall
          have hzero : (Finset.univ : Finset (Fin (d + 1))).sum (fun i => c4c1b_flip x (rs i)) = 0 :=
            Finset.sum_eq_zero (fun i _ => by
              have := hall i
              unfold c4c1b_flip at this ⊢
              split_ifs at this ⊢ <;> omega)
          omega
        rcases hex with ⟨i0, hi0⟩
        have hri0 : 2 * x < rs i0 := by unfold c4c1b_flip at hi0; split_ifs at hi0 <;> omega
        have := c4c1b_sum_ge_one_part rs hrs1 i0
        omega
      · by_cases hr2 : r ≤ 3 * x
        · have hcr := c4c1b_c_block2_pos x r hxe hx (by omega) hr2
          have hlt4 : ∀ a ∈ List.ofFn (fun i => c4c1b_c x (rs i)), a < 2 ^ 2 := by
            intro a ha
            rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
            have hri : rs i ≤ 2 * x := by
              have := c4c1b_sum_ge_one_part rs hrs1 i
              omega
            by_cases hi0 : rs i ≤ x
            · have := c4c1b_c_block0 x (rs i) hx (hrs1 i) hi0; omega
            · have := c4c1b_c_block1 x (rs i) hxe hx (by omega) hri; omega
          have hlt := c4c1b_foldr_lt_two_pow 2 _ hlt4
          omega
        · by_cases hr3 : r ≤ 4 * x
          · have hcr := c4c1b_c_block3 x r hxe hx (by omega) hr3
            have hfr : c4c1b_flip x r = 1 := by unfold c4c1b_flip; rw [if_pos (by omega)]
            rw [hfr] at hflip_eq
            have hex : ∃ i : Fin (d + 1), c4c1b_flip x (rs i) = 1 := by
              by_contra hall
              push_neg at hall
              have hzero : (Finset.univ : Finset (Fin (d + 1))).sum (fun i => c4c1b_flip x (rs i)) = 0 :=
                Finset.sum_eq_zero (fun i _ => by
                  have := hall i
                  unfold c4c1b_flip at this ⊢
                  split_ifs at this ⊢ <;> omega)
              omega
            rcases hex with ⟨i0, hi0⟩
            have hri0 : 2 * x < rs i0 ∧ rs i0 ≤ 4 * x := by
              unfold c4c1b_flip at hi0; split_ifs at hi0 <;> omega
            have hothers : ∀ i : Fin (d + 1), i ≠ i0 → rs i ≤ x := by
              intro i hne
              have := c4c1b_sum_ge_two_parts rs hrs1 i0 i hne.symm
              omega
            have hbit : ((List.ofFn fun i => c4c1b_c x (rs i)).foldr Nat.xor 0 / 2) % 2 = 1 := by
              rw [heq, hcr]; omega
            rcases c4c1b_foldr_bit1_exists _ hbit with ⟨a, ha, hab⟩
            rcases c4c1b_mem_ofFn_exists ha with ⟨i1, rfl⟩
            have hi1_eq : i1 = i0 := by
              by_contra hne
              have := c4c1b_c_block0 x (rs i1) hx (hrs1 i1) (hothers i1 hne)
              omega
            rw [hi1_eq] at hab
            by_cases h2z : rs i0 = 2 * x + 1
            · rw [h2z] at hab; have := c4c1b_c_block2_zero x hx; omega
            · by_cases h2p : rs i0 ≤ 3 * x
              · have := c4c1b_c_block2_pos x (rs i0) hxe hx (by omega) h2p; omega
              · have := c4c1b_sum_ge_one_part rs hrs1 i0; omega
          · by_cases hr4 : r ≤ 5 * x
            · have hcr := c4c1b_c_block4 x r hxe hx (by omega) hr4
              have hfr : c4c1b_flip x r = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
              rw [hfr] at hflip_eq
              have hex4 : ∃ i : Fin (d + 1), 4 ≤ c4c1b_c x (rs i) := by
                by_contra hall
                push_neg at hall
                have hlt := c4c1b_foldr_lt_two_pow 2 (List.ofFn fun i => c4c1b_c x (rs i)) (by
                  intro a ha
                  rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
                  exact hall i)
                omega
              rcases hex4 with ⟨i0, hi0⟩
              have hri0 : 2 * x + 2 ≤ rs i0 := c4c1b_c_ge4_imp x (rs i0) hxe hx (hrs1 i0) hi0
              have hri0_le : rs i0 ≤ 4 * x := by
                have := c4c1b_sum_ge_one_part rs hrs1 i0
                omega
              have hflip0 : c4c1b_flip x (rs i0) = 1 := by
                unfold c4c1b_flip; rw [if_pos (by omega)]
              have hother_flip : ∀ i : Fin (d + 1), i ≠ i0 → c4c1b_flip x (rs i) = 0 := by
                intro i hne
                have := c4c1b_sum_ge_two_parts rs hrs1 i0 i hne.symm
                unfold c4c1b_flip; rw [if_neg (by omega)]
              have hsum_flip : (Finset.univ : Finset (Fin (d + 1))).sum (fun i => c4c1b_flip x (rs i)) = 1 := by
                rw [Finset.sum_eq_single i0 (fun i _ hne => hother_flip i hne) (by simp)]
                exact hflip0
              omega
            · have hcr := c4c1b_c_block5 x r hxe hx (by omega) hr
              have hfr : c4c1b_flip x r = 0 := by unfold c4c1b_flip; rw [if_neg (by omega)]
              rw [hfr] at hflip_eq
              have hno6 : ∀ i : Fin (d + 1), c4c1b_c x (rs i) < 6 := by
                intro i
                by_contra hge
                have hri := c4c1b_c_ge6_imp x (rs i) hxe hx (hrs1 i) (by omega)
                have := c4c1b_sum_ge_one_part rs hrs1 i
                omega
              have hex4 : ∃ i : Fin (d + 1), 4 ≤ c4c1b_c x (rs i) := by
                by_contra hall
                push_neg at hall
                have hlt := c4c1b_foldr_lt_two_pow 2 (List.ofFn fun i => c4c1b_c x (rs i)) (by
                  intro a ha
                  rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
                  exact hall i)
                omega
              rcases hex4 with ⟨i0, hi0⟩
              have hbit : ((List.ofFn fun i => c4c1b_c x (rs i)).foldr Nat.xor 0 / 2) % 2 = 1 := by
                rw [heq, hcr]; omega
              rcases c4c1b_foldr_bit1_exists _ hbit with ⟨a, ha, hab⟩
              rcases c4c1b_mem_ofFn_exists ha with ⟨i1, rfl⟩
              have hi1_lt4 : c4c1b_c x (rs i1) < 4 := by
                have := hno6 i1; omega
              have hi1_ge2 : 2 ≤ c4c1b_c x (rs i1) := by omega
              have hne01 : i0 ≠ i1 := by
                intro heq01; subst heq01; omega
              have hri0 : 2 * x + 2 ≤ rs i0 := c4c1b_c_ge4_imp x (rs i0) hxe hx (hrs1 i0) hi0
              have hri1 : x + 1 ≤ rs i1 := c4c1b_c_ge2_imp x (rs i1) hx (hrs1 i1) hi1_ge2
              have hri0_le : rs i0 ≤ 4 * x := by
                have := c4c1b_sum_ge_two_parts rs hrs1 i0 i1 hne01
                omega
              have hflip0 : c4c1b_flip x (rs i0) = 1 := by
                unfold c4c1b_flip; rw [if_pos (by omega)]
              have hex2 : ∃ i2 : Fin (d + 1), i2 ≠ i0 ∧ c4c1b_flip x (rs i2) = 1 := by
                by_contra hall
                push_neg at hall
                have hsum_flip : (Finset.univ : Finset (Fin (d + 1))).sum (fun i => c4c1b_flip x (rs i)) = 1 := by
                  rw [Finset.sum_eq_single i0 (fun i _ hne => by
                    have := hall i hne
                    unfold c4c1b_flip at this ⊢
                    split_ifs at this ⊢ <;> omega) (by simp)]
                  exact hflip0
                omega
              rcases hex2 with ⟨i2, hne20, hflip2⟩
              have hri2 : 2 * x < rs i2 := by unfold c4c1b_flip at hflip2; split_ifs at hflip2 <;> omega
              by_cases h21 : i2 = i1
              · subst h21
                have hri1_ge3 : 3 * x + 1 ≤ rs i2 := by
                  by_contra hlt3
                  by_cases h2z : rs i2 = 2 * x + 1
                  · rw [h2z] at hi1_ge2; have := c4c1b_c_block2_zero x hx; omega
                  · have := c4c1b_c_block2_pos x (rs i2) hxe hx (by omega) (by omega); omega
                have := c4c1b_sum_ge_two_parts rs hrs1 i0 i2 hne01
                omega
              · have := c4c1b_sum_ge_three_parts rs hrs1 i0 i1 i2 hne01 hne20.symm (Ne.symm h21)
                omega

private lemma c4c1b_no_hit_odd (x d r : ℕ) (hxe : Even x) (hx4 : 4 ≤ x)
    (hdx : 3 * x < d) (rs : Fin (d + 1) → ℕ)
    (hrs1 : ∀ i, 1 ≤ rs i) (hsum : (Finset.univ : Finset (Fin (d + 1))).sum rs = r)
    (hr : r ≤ 6 * x) :
    (List.ofFn fun i => c4c1b_c x (rs i)).foldr Nat.xor 0 ≠ c4c1b_c x r := by
  intro heq
  have hx : 0 < x := by omega
  have hsum_lb : d + 1 ≤ r := by
    calc d + 1 = (Finset.univ : Finset (Fin (d + 1))).sum (fun _ => 1) := by simp
      _ ≤ (Finset.univ : Finset (Fin (d + 1))).sum rs := Finset.sum_le_sum (fun i _ => hrs1 i)
      _ = r := hsum
  by_cases hr3 : r ≤ 4 * x
  · have hcr := c4c1b_c_block3 x r hxe hx (by omega) hr3
    have hlt2 : ∀ a ∈ List.ofFn (fun i => c4c1b_c x (rs i)), a < 2 ^ 1 := by
      intro a ha
      rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
      have hri : rs i ≤ x := by
        have := c4c1b_sum_ge_one_part rs hrs1 i
        omega
      have := c4c1b_c_block0 x (rs i) hx (hrs1 i) hri
      omega
    have hlt := c4c1b_foldr_lt_two_pow 1 _ hlt2
    omega
  · by_cases hr4 : r ≤ 5 * x
    · have hcr := c4c1b_c_block4 x r hxe hx (by omega) hr4
      have hlt4 : ∀ a ∈ List.ofFn (fun i => c4c1b_c x (rs i)), a < 2 ^ 2 := by
        intro a ha
        rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
        have hri : rs i ≤ 2 * x := by
          have := c4c1b_sum_ge_one_part rs hrs1 i
          omega
        by_cases hi0 : rs i ≤ x
        · have := c4c1b_c_block0 x (rs i) hx (hrs1 i) hi0; omega
        · have := c4c1b_c_block1 x (rs i) hxe hx (by omega) hri; omega
      have hlt := c4c1b_foldr_lt_two_pow 2 _ hlt4
      omega
    · have hcr := c4c1b_c_block5 x r hxe hx (by omega) hr
      have hno6 : ∀ i : Fin (d + 1), c4c1b_c x (rs i) < 6 := by
        intro i
        by_contra hge
        have hri := c4c1b_c_ge6_imp x (rs i) hxe hx (hrs1 i) (by omega)
        have := c4c1b_sum_ge_one_part rs hrs1 i
        omega
      have hex4 : ∃ i : Fin (d + 1), 4 ≤ c4c1b_c x (rs i) := by
        by_contra hall
        push_neg at hall
        have hlt := c4c1b_foldr_lt_two_pow 2 (List.ofFn fun i => c4c1b_c x (rs i)) (by
          intro a ha
          rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
          exact hall i)
        omega
      rcases hex4 with ⟨i0, hi0⟩
      have hbit : ((List.ofFn fun i => c4c1b_c x (rs i)).foldr Nat.xor 0 / 2) % 2 = 1 := by
        rw [heq, hcr]; omega
      rcases c4c1b_foldr_bit1_exists _ hbit with ⟨a, ha, hab⟩
      rcases c4c1b_mem_ofFn_exists ha with ⟨i1, rfl⟩
      have hi1_lt4 : c4c1b_c x (rs i1) < 4 := by have := hno6 i1; omega
      have hi1_ge2 : 2 ≤ c4c1b_c x (rs i1) := by omega
      have hne01 : i0 ≠ i1 := by intro h; subst h; omega
      have hri0 : 2 * x + 2 ≤ rs i0 := c4c1b_c_ge4_imp x (rs i0) hxe hx (hrs1 i0) hi0
      have hri1 : x + 1 ≤ rs i1 := c4c1b_c_ge2_imp x (rs i1) hx (hrs1 i1) hi1_ge2
      have := c4c1b_sum_ge_two_parts rs hrs1 i0 i1 hne01
      omega

private lemma c4c1b_no_hit (x n d : ℕ) (hxe : Even x) (hx4 : 4 ≤ x) (hn : 1 ≤ n)
    (hd : d = 1 ∨ (Even d ∧ x ≤ d) ∨ (Odd d ∧ 3 * x < d))
    (piles : Fin (d + 1) → ℕ) (hp : ∀ i, 1 ≤ piles i)
    (hsum : (Finset.univ : Finset (Fin (d + 1))).sum piles = n) :
    (List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0 ≠ c4c1b_f x n := by
  intro heq
  let qs : Fin (d + 1) → ℕ := fun i => (piles i - 1) / (6 * x)
  let rs : Fin (d + 1) → ℕ := fun i => (piles i - 1) % (6 * x) + 1
  let Q : ℕ := (n - 1) / (6 * x)
  let r : ℕ := (n - 1) % (6 * x) + 1
  have hQ_eq : (List.ofFn qs).foldr Nat.xor 0 = Q := by
    have hdiv : ((List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0) / 8 = c4c1b_f x n / 8 := by
      rw [heq]
    rw [c4c1b_foldr_div_eight, c4c1b_f_div_eight, List.map_ofFn] at hdiv
    simpa [Function.comp, qs, Q, c4c1b_f_div_eight] using hdiv
  have hQ_le : Q ≤ (Finset.univ : Finset (Fin (d + 1))).sum qs := by
    rw [← hQ_eq, ← c4c1b_sum_ofFn]
    exact c4c1b_foldr_le_sum _
  have hdecomp : ∀ i, piles i = 6 * x * qs i + rs i := fun i => by
    have h1 := Nat.div_add_mod (piles i - 1) (6 * x)
    have h2 := hp i
    dsimp only [qs, rs]
    omega
  have hndecomp : n = 6 * x * Q + r := by
    have h1 := Nat.div_add_mod (n - 1) (6 * x)
    dsimp only [Q, r]
    omega
  have hr_le : r ≤ 6 * x := by
    have := Nat.mod_lt (n - 1) (show 0 < 6 * x by omega)
    dsimp only [r]
    omega
  have hsum_split : 6 * x * (Finset.univ : Finset (Fin (d + 1))).sum qs +
      (Finset.univ : Finset (Fin (d + 1))).sum rs = 6 * x * Q + r := by
    rw [← hndecomp, ← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hdecomp i).symm)
  have hrs1 : ∀ i, 1 ≤ rs i := fun i => by dsimp only [rs]; omega
  have hsum_rs_ge : d + 1 ≤ (Finset.univ : Finset (Fin (d + 1))).sum rs := by
    calc d + 1 = (Finset.univ : Finset (Fin (d + 1))).sum (fun _ => 1) := by simp
      _ ≤ (Finset.univ : Finset (Fin (d + 1))).sum rs := Finset.sum_le_sum (fun i _ => hrs1 i)
  have hsum_q : (Finset.univ : Finset (Fin (d + 1))).sum qs = Q := by
    by_contra hne
    have hge : Q + 1 ≤ (Finset.univ : Finset (Fin (d + 1))).sum qs := by omega
    have hmul : 6 * x * (Q + 1) ≤ 6 * x * (Finset.univ : Finset (Fin (d + 1))).sum qs :=
      Nat.mul_le_mul_left (6 * x) hge
    have hexpand : 6 * x * (Q + 1) = 6 * x * Q + 6 * x := by ring
    omega
  have hsum_r : (Finset.univ : Finset (Fin (d + 1))).sum rs = r := by
    rw [hsum_q] at hsum_split
    omega
  have hc_eq : (List.ofFn fun i => c4c1b_c x (rs i)).foldr Nat.xor 0 = c4c1b_c x r := by
    have hmod : ((List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0) % 8 = c4c1b_f x n % 8 := by
      rw [heq]
    rw [c4c1b_foldr_mod_eight, c4c1b_f_mod_eight, List.map_ofFn] at hmod
    simpa [Function.comp, rs, r, c4c1b_f_mod_eight] using hmod
  rcases hd with rfl | ⟨hde, hdx⟩ | ⟨_, hdx⟩
  · have h01 : rs 0 + rs 1 = r := by
      simpa [Fin.sum_univ_two] using hsum_r
    have hxor01 : c4c1b_c x (rs 0) ^^^ c4c1b_c x (rs 1) = c4c1b_c x r := by
      simpa [List.ofFn_succ] using hc_eq
    exact c4c1b_no_hit_d1 x (rs 0) (rs 1) r hxe hx4 (hrs1 0) (hrs1 1) h01 hr_le hxor01
  · exact c4c1b_no_hit_even x d r hxe hx4 hde hdx rs hrs1 hsum_r hr_le hc_eq
  · exact c4c1b_no_hit_odd x d r hxe hx4 hdx rs hrs1 hsum_r hr_le hc_eq

private lemma c4c1b_reach_d1 (x n v a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = n)
    (hxor : c4c1b_f x a ^^^ c4c1b_f x b = v) :
    ∃ d ∈ ({1, x} : Set ℕ), ∃ piles : Fin (d + 1) → ℕ,
      (∀ i, 1 ≤ piles i) ∧
      (Finset.univ : Finset (Fin (d + 1))).sum piles = n ∧
      (List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0 = v := by
  refine ⟨1, by simp, ![a, b], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · simpa [Fin.sum_univ_two] using hab
  · simpa [List.ofFn_succ] using hxor

private lemma c4c1b_foldr_const_zero (k : ℕ) :
    (List.replicate k (0 : ℕ)).foldr Nat.xor 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.foldr_cons]
    rw [ih]
    rfl

private lemma c4c1b_foldr_all_zero (l : List ℕ) (h : ∀ a ∈ l, a = 0) :
    l.foldr Nat.xor 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    rfl

private lemma c4c1b_reach_dx_1 (x n v s1 m : ℕ) (hx4 : 4 ≤ x)
    (hs1 : 1 ≤ s1) (hm : 1 ≤ m) (hsum : s1 + 2 * m + (x - 2) = n)
    (hxor : c4c1b_f x s1 = v) :
    ∃ d ∈ ({1, x} : Set ℕ), ∃ piles : Fin (d + 1) → ℕ,
      (∀ i, 1 ≤ piles i) ∧
      (Finset.univ : Finset (Fin (d + 1))).sum piles = n ∧
      (List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0 = v := by
  let piles : Fin (x + 1) → ℕ := fun i =>
    if i.val = 0 then s1 else if i.val = 1 then m else if i.val = 2 then m else 1
  refine ⟨x, by simp, piles, ?_, ?_, ?_⟩
  · intro i
    dsimp only [piles]
    split_ifs <;> omega
  · have hstep : ∀ k (hk : 3 ≤ k),
        (Finset.univ : Finset (Fin k)).sum
          (fun i => if i.val = 0 then s1 else if i.val = 1 then m else if i.val = 2 then m else 1) =
        s1 + 2 * m + (k - 3) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        by_cases hk3 : k = 2
        · subst hk3
          simp [Fin.sum_univ_two]
          ring
        · have ih' := ih (by omega)
          have hlast : (if (Fin.last k).val = 0 then s1 else if (Fin.last k).val = 1 then m
              else if (Fin.last k).val = 2 then m else 1) = 1 := by
            simp only [Fin.val_last]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hlast]
          have hcast : (Finset.univ : Finset (Fin k)).sum
              (fun i => if (i.castSucc).val = 0 then s1 else if (i.castSucc).val = 1 then m
                else if (i.castSucc).val = 2 then m else 1) = s1 + 2 * m + (k - 3) := ih'
          rw [hcast]
          omega
    have := hstep (x + 1) (by omega)
    dsimp only [piles]
    omega
  · have hf1 : c4c1b_f x 1 = 0 := by
      rw [c4c1b_f_eq_c x 1 le_rfl (by omega), c4c1b_c_block0 x 1 (by omega) le_rfl (by omega)]
    have hstep : ∀ k (hk : 3 ≤ k),
        (List.ofFn (fun i : Fin k => c4c1b_f x
          (if i.val = 0 then s1 else if i.val = 1 then m else if i.val = 2 then m else 1))).foldr Nat.xor 0 =
        c4c1b_f x s1 := by
      intro k hk
      rcases k with _ | _ | _ | k
      · omega
      · omega
      · omega
      · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
            List.foldr_cons, List.foldr_cons, List.foldr_cons]
        have h0 : (if (0 : Fin (k + 3)).val = 0 then s1 else if (0 : Fin (k + 3)).val = 1 then m else if (0 : Fin (k + 3)).val = 2 then m else 1) = s1 := rfl
        have h1 : (if (Fin.succ (0 : Fin (k + 2))).val = 0 then s1 else if (Fin.succ (0 : Fin (k + 2))).val = 1 then m else if (Fin.succ (0 : Fin (k + 2))).val = 2 then m else 1) = m := rfl
        have h2 : (if (Fin.succ (Fin.succ (0 : Fin (k + 1)))).val = 0 then s1 else if (Fin.succ (Fin.succ (0 : Fin (k + 1)))).val = 1 then m else if (Fin.succ (Fin.succ (0 : Fin (k + 1)))).val = 2 then m else 1) = m := rfl
        rw [h0, h1, h2]
        have htail : (List.ofFn (fun i : Fin k => c4c1b_f x
            (if i.succ.succ.succ.val = 0 then s1 else if i.succ.succ.succ.val = 1 then m
              else if i.succ.succ.succ.val = 2 then m else 1))).foldr Nat.xor 0 = 0 := by
          apply c4c1b_foldr_all_zero
          intro a ha
          rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
          simp only [Fin.val_succ]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hf1
        rw [htail]
        change c4c1b_f x s1 ^^^ (c4c1b_f x m ^^^ (c4c1b_f x m ^^^ 0)) = c4c1b_f x s1
        rw [Nat.xor_zero, Nat.xor_self, Nat.xor_zero]
    rw [hstep (x + 1) (by omega), hxor]

private lemma c4c1b_reach_dx_2 (x n v s1 s2 m : ℕ) (hx4 : 4 ≤ x)
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hm : 1 ≤ m) (hsum : s1 + s2 + 2 * m + (x - 3) = n)
    (hxor : c4c1b_f x s1 ^^^ c4c1b_f x s2 = v) :
    ∃ d ∈ ({1, x} : Set ℕ), ∃ piles : Fin (d + 1) → ℕ,
      (∀ i, 1 ≤ piles i) ∧
      (Finset.univ : Finset (Fin (d + 1))).sum piles = n ∧
      (List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0 = v := by
  let piles : Fin (x + 1) → ℕ := fun i =>
    if i.val = 0 then s1 else if i.val = 1 then s2 else if i.val = 2 then m
      else if i.val = 3 then m else 1
  refine ⟨x, by simp, piles, ?_, ?_, ?_⟩
  · intro i
    dsimp only [piles]
    split_ifs <;> omega
  · have hstep : ∀ k (hk : 4 ≤ k),
        (Finset.univ : Finset (Fin k)).sum
          (fun i => if i.val = 0 then s1 else if i.val = 1 then s2 else if i.val = 2 then m
            else if i.val = 3 then m else 1) =
        s1 + s2 + 2 * m + (k - 4) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        by_cases hk4 : k = 3
        · subst hk4
          simp [Fin.sum_univ_three]
          ring
        · have ih' := ih (by omega)
          have hlast : (if (Fin.last k).val = 0 then s1 else if (Fin.last k).val = 1 then s2
              else if (Fin.last k).val = 2 then m else if (Fin.last k).val = 3 then m else 1) = 1 := by
            simp only [Fin.val_last]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hlast]
          have hcast : (Finset.univ : Finset (Fin k)).sum
              (fun i => if (i.castSucc).val = 0 then s1 else if (i.castSucc).val = 1 then s2
                else if (i.castSucc).val = 2 then m else if (i.castSucc).val = 3 then m else 1) =
              s1 + s2 + 2 * m + (k - 4) := ih'
          rw [hcast]
          omega
    have := hstep (x + 1) (by omega)
    dsimp only [piles]
    omega
  · have hf1 : c4c1b_f x 1 = 0 := by
      rw [c4c1b_f_eq_c x 1 le_rfl (by omega), c4c1b_c_block0 x 1 (by omega) le_rfl (by omega)]
    have hstep : ∀ k (hk : 4 ≤ k),
        (List.ofFn (fun i : Fin k => c4c1b_f x
          (if i.val = 0 then s1 else if i.val = 1 then s2 else if i.val = 2 then m
            else if i.val = 3 then m else 1))).foldr Nat.xor 0 =
        c4c1b_f x s1 ^^^ c4c1b_f x s2 := by
      intro k hk
      rcases k with _ | _ | _ | _ | k
      · omega
      · omega
      · omega
      · omega
      · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
            List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons]
        have h0 : (if (0 : Fin (k + 4)).val = 0 then s1 else if (0 : Fin (k + 4)).val = 1 then s2 else if (0 : Fin (k + 4)).val = 2 then m else if (0 : Fin (k + 4)).val = 3 then m else 1) = s1 := rfl
        have h1 : (if (Fin.succ (0 : Fin (k + 3))).val = 0 then s1 else if (Fin.succ (0 : Fin (k + 3))).val = 1 then s2 else if (Fin.succ (0 : Fin (k + 3))).val = 2 then m else if (Fin.succ (0 : Fin (k + 3))).val = 3 then m else 1) = s2 := rfl
        have h2 : (if (Fin.succ (Fin.succ (0 : Fin (k + 2)))).val = 0 then s1 else if (Fin.succ (Fin.succ (0 : Fin (k + 2)))).val = 1 then s2 else if (Fin.succ (Fin.succ (0 : Fin (k + 2)))).val = 2 then m else if (Fin.succ (Fin.succ (0 : Fin (k + 2)))).val = 3 then m else 1) = m := rfl
        have h3 : (if (Fin.succ (Fin.succ (Fin.succ (0 : Fin (k + 1))))).val = 0 then s1 else if (Fin.succ (Fin.succ (Fin.succ (0 : Fin (k + 1))))).val = 1 then s2 else if (Fin.succ (Fin.succ (Fin.succ (0 : Fin (k + 1))))).val = 2 then m else if (Fin.succ (Fin.succ (Fin.succ (0 : Fin (k + 1))))).val = 3 then m else 1) = m := rfl
        rw [h0, h1, h2, h3]
        have htail : (List.ofFn (fun i : Fin k => c4c1b_f x
            (if i.succ.succ.succ.succ.val = 0 then s1 else if i.succ.succ.succ.succ.val = 1 then s2
              else if i.succ.succ.succ.succ.val = 2 then m else if i.succ.succ.succ.succ.val = 3 then m else 1))).foldr Nat.xor 0 = 0 := by
          apply c4c1b_foldr_all_zero
          intro a ha
          rcases c4c1b_mem_ofFn_exists ha with ⟨i, rfl⟩
          simp only [Fin.val_succ]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hf1
        rw [htail]
        change c4c1b_f x s1 ^^^ (c4c1b_f x s2 ^^^ (c4c1b_f x m ^^^ (c4c1b_f x m ^^^ 0))) =
          c4c1b_f x s1 ^^^ c4c1b_f x s2
        rw [Nat.xor_zero, Nat.xor_self, Nat.xor_zero]
    rw [hstep (x + 1) (by omega), hxor]

private lemma c4c1b_reach_dx_seed (x n q c : ℕ) (hxe : Even x) (hx4 : 4 ≤ x)
    (hc : c < 8)
    (hfit : (c = 0 ∧ (n % 2 = 1 ∧ 6 * x * q + x + 1 ≤ n ∨ n % 2 = 0 ∧ 6 * x * q + 3 * x + 2 ≤ n)) ∨
            (c = 1 ∧ (n % 2 = 0 ∧ 6 * x * q + x + 2 ≤ n ∨ n % 2 = 1 ∧ 6 * x * q + 3 * x + 1 ≤ n)) ∨
            (c = 2 ∧ (n % 2 = 1 ∧ 6 * x * q + 2 * x + 1 ≤ n ∨ n % 2 = 0 ∧ 6 * x * q + 4 * x + 2 ≤ n)) ∨
            (c = 3 ∧ (n % 2 = 0 ∧ 6 * x * q + 2 * x + 2 ≤ n ∨ n % 2 = 1 ∧ 6 * x * q + 4 * x + 1 ≤ n)) ∨
            (c = 4 ∧ (n % 2 = 0 ∧ 6 * x * q + 3 * x + 2 ≤ n ∨ n % 2 = 1 ∧ 6 * x * q + 5 * x + 1 ≤ n)) ∨
            (c = 5 ∧ (n % 2 = 1 ∧ 6 * x * q + 3 * x + 3 ≤ n ∨ n % 2 = 0 ∧ 6 * x * q + 5 * x + 2 ≤ n)) ∨
            (c = 6 ∧ (n % 2 = 0 ∧ 6 * x * q + 4 * x + 2 ≤ n ∨ n % 2 = 1 ∧ 6 * x * q + 6 * x + 1 ≤ n)) ∨
            (c = 7 ∧ (n % 2 = 1 ∧ 6 * x * q + 4 * x + 3 ≤ n ∨ n % 2 = 0 ∧ 6 * x * q + 6 * x + 2 ≤ n))) :
    ∃ d ∈ ({1, x} : Set ℕ), ∃ piles : Fin (d + 1) → ℕ,
      (∀ i, 1 ≤ piles i) ∧
      (Finset.univ : Finset (Fin (d + 1))).sum piles = n ∧
      (List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0 = 8 * q + c := by
  have hx : 0 < x := by omega
  rcases hxe with ⟨hx_half, rfl⟩
  have hxe' : Even (hx_half + hx_half) := ⟨hx_half, rfl⟩
  have hev_q : 6 * (hx_half + hx_half) * q = 2 * (3 * (hx_half + hx_half) * q) := by ring
  rcases hfit with ⟨rfl, ⟨hpar, hle⟩ | ⟨hpar, hle⟩⟩ |
    ⟨rfl, ⟨hpar, hle⟩ | ⟨hpar, hle⟩⟩ |
    ⟨rfl, ⟨hpar, hle⟩ | ⟨hpar, hle⟩⟩ |
    ⟨rfl, ⟨hpar, hle⟩ | ⟨hpar, hle⟩⟩ |
    ⟨rfl, ⟨hpar, hle⟩ | ⟨hpar, hle⟩⟩ |
    ⟨rfl, ⟨hpar, hle⟩ | ⟨hpar, hle⟩⟩ |
    ⟨rfl, ⟨hpar, hle⟩ | ⟨hpar, hle⟩⟩ |
    ⟨rfl, ⟨hpar, hle⟩ | ⟨hpar, hle⟩⟩
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 0)
      (6 * (hx_half + hx_half) * q + 1) ((n - (6 * (hx_half + hx_half) * q + 1) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q 1 hx le_rfl, c4c1b_f_eq_c _ 1 le_rfl (by omega),
        c4c1b_c_block0 _ 1 hx le_rfl (by omega)]
  · apply c4c1b_reach_dx_2 (hx_half + hx_half) n (8 * q + 0)
      (6 * (hx_half + hx_half) * q + 2) (2 * (hx_half + hx_half) + 1)
      ((n - (6 * (hx_half + hx_half) * q + 2) - (2 * (hx_half + hx_half) + 1) - (hx_half + hx_half - 3)) / 2)
      hx4 (by omega) (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q 2 hx (by omega), c4c1b_f_eq_c _ 2 (by omega) (by omega),
        c4c1b_c_block0 _ 2 hx (by omega) (by omega),
        c4c1b_f_eq_c _ (2 * (hx_half + hx_half) + 1) (by omega) (by omega),
        c4c1b_c_block2_zero _ hx]
    have := c4c1b_xor_eight_add q 1 0 1 (by omega) (by omega)
    simpa using this
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 1)
      (6 * (hx_half + hx_half) * q + 2) ((n - (6 * (hx_half + hx_half) * q + 2) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q 2 hx (by omega), c4c1b_f_eq_c _ 2 (by omega) (by omega),
        c4c1b_c_block0 _ 2 hx (by omega) (by omega)]
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 1)
      (6 * (hx_half + hx_half) * q + (2 * (hx_half + hx_half) + 1))
      ((n - (6 * (hx_half + hx_half) * q + (2 * (hx_half + hx_half) + 1)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (2 * (hx_half + hx_half) + 1) hx (by omega),
        c4c1b_f_eq_c _ (2 * (hx_half + hx_half) + 1) (by omega) (by omega),
        c4c1b_c_block2_zero _ hx]
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 2)
      (6 * (hx_half + hx_half) * q + (hx_half + hx_half + 1))
      ((n - (6 * (hx_half + hx_half) * q + (hx_half + hx_half + 1)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (hx_half + hx_half + 1) hx (by omega),
        c4c1b_f_eq_c _ (hx_half + hx_half + 1) (by omega) (by omega),
        c4c1b_c_block1 _ (hx_half + hx_half + 1) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 2)
      (6 * (hx_half + hx_half) * q + (3 * (hx_half + hx_half) + 2))
      ((n - (6 * (hx_half + hx_half) * q + (3 * (hx_half + hx_half) + 2)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (3 * (hx_half + hx_half) + 2) hx (by omega),
        c4c1b_f_eq_c _ (3 * (hx_half + hx_half) + 2) (by omega) (by omega),
        c4c1b_c_block3 _ (3 * (hx_half + hx_half) + 2) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 3)
      (6 * (hx_half + hx_half) * q + (hx_half + hx_half + 2))
      ((n - (6 * (hx_half + hx_half) * q + (hx_half + hx_half + 2)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (hx_half + hx_half + 2) hx (by omega),
        c4c1b_f_eq_c _ (hx_half + hx_half + 2) (by omega) (by omega),
        c4c1b_c_block1 _ (hx_half + hx_half + 2) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 3)
      (6 * (hx_half + hx_half) * q + (3 * (hx_half + hx_half) + 1))
      ((n - (6 * (hx_half + hx_half) * q + (3 * (hx_half + hx_half) + 1)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (3 * (hx_half + hx_half) + 1) hx (by omega),
        c4c1b_f_eq_c _ (3 * (hx_half + hx_half) + 1) (by omega) (by omega),
        c4c1b_c_block3 _ (3 * (hx_half + hx_half) + 1) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 4)
      (6 * (hx_half + hx_half) * q + (2 * (hx_half + hx_half) + 2))
      ((n - (6 * (hx_half + hx_half) * q + (2 * (hx_half + hx_half) + 2)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (2 * (hx_half + hx_half) + 2) hx (by omega),
        c4c1b_f_eq_c _ (2 * (hx_half + hx_half) + 2) (by omega) (by omega),
        c4c1b_c_block2_pos _ (2 * (hx_half + hx_half) + 2) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 4)
      (6 * (hx_half + hx_half) * q + (4 * (hx_half + hx_half) + 1))
      ((n - (6 * (hx_half + hx_half) * q + (4 * (hx_half + hx_half) + 1)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (4 * (hx_half + hx_half) + 1) hx (by omega),
        c4c1b_f_eq_c _ (4 * (hx_half + hx_half) + 1) (by omega) (by omega),
        c4c1b_c_block4 _ (4 * (hx_half + hx_half) + 1) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 5)
      (6 * (hx_half + hx_half) * q + (2 * (hx_half + hx_half) + 3))
      ((n - (6 * (hx_half + hx_half) * q + (2 * (hx_half + hx_half) + 3)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (2 * (hx_half + hx_half) + 3) hx (by omega),
        c4c1b_f_eq_c _ (2 * (hx_half + hx_half) + 3) (by omega) (by omega),
        c4c1b_c_block2_pos _ (2 * (hx_half + hx_half) + 3) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 5)
      (6 * (hx_half + hx_half) * q + (4 * (hx_half + hx_half) + 2))
      ((n - (6 * (hx_half + hx_half) * q + (4 * (hx_half + hx_half) + 2)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (4 * (hx_half + hx_half) + 2) hx (by omega),
        c4c1b_f_eq_c _ (4 * (hx_half + hx_half) + 2) (by omega) (by omega),
        c4c1b_c_block4 _ (4 * (hx_half + hx_half) + 2) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_2 (hx_half + hx_half) n (8 * q + 6)
      (6 * (hx_half + hx_half) * q + (hx_half + hx_half + 1)) (2 * (hx_half + hx_half) + 2)
      ((n - (6 * (hx_half + hx_half) * q + (hx_half + hx_half + 1)) - (2 * (hx_half + hx_half) + 2) - (hx_half + hx_half - 3)) / 2)
      hx4 (by omega) (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (hx_half + hx_half + 1) hx (by omega),
        c4c1b_f_eq_c _ (hx_half + hx_half + 1) (by omega) (by omega),
        c4c1b_c_block1 _ (hx_half + hx_half + 1) hxe' hx (by omega) (by omega),
        c4c1b_f_eq_c _ (2 * (hx_half + hx_half) + 2) (by omega) (by omega),
        c4c1b_c_block2_pos _ (2 * (hx_half + hx_half) + 2) hxe' hx (by omega) (by omega)]
    have h1 : 2 + (hx_half + hx_half + 1 - 1) % 2 = 2 := by omega
    have h2 : 4 + (1 - (2 * (hx_half + hx_half) + 2 - 1) % 2) = 4 := by omega
    rw [h1, h2]
    have := c4c1b_xor_eight_add q 2 0 4 (by omega) (by omega)
    simpa using this
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 6)
      (6 * (hx_half + hx_half) * q + (5 * (hx_half + hx_half) + 1))
      ((n - (6 * (hx_half + hx_half) * q + (5 * (hx_half + hx_half) + 1)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (5 * (hx_half + hx_half) + 1) hx (by omega),
        c4c1b_f_eq_c _ (5 * (hx_half + hx_half) + 1) (by omega) (by omega),
        c4c1b_c_block5 _ (5 * (hx_half + hx_half) + 1) hxe' hx (by omega) (by omega)]
    omega
  · apply c4c1b_reach_dx_2 (hx_half + hx_half) n (8 * q + 7)
      (6 * (hx_half + hx_half) * q + (hx_half + hx_half + 2)) (2 * (hx_half + hx_half) + 2)
      ((n - (6 * (hx_half + hx_half) * q + (hx_half + hx_half + 2)) - (2 * (hx_half + hx_half) + 2) - (hx_half + hx_half - 3)) / 2)
      hx4 (by omega) (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (hx_half + hx_half + 2) hx (by omega),
        c4c1b_f_eq_c _ (hx_half + hx_half + 2) (by omega) (by omega),
        c4c1b_c_block1 _ (hx_half + hx_half + 2) hxe' hx (by omega) (by omega),
        c4c1b_f_eq_c _ (2 * (hx_half + hx_half) + 2) (by omega) (by omega),
        c4c1b_c_block2_pos _ (2 * (hx_half + hx_half) + 2) hxe' hx (by omega) (by omega)]
    have h1 : 2 + (hx_half + hx_half + 2 - 1) % 2 = 3 := by omega
    have h2 : 4 + (1 - (2 * (hx_half + hx_half) + 2 - 1) % 2) = 4 := by omega
    rw [h1, h2]
    have := c4c1b_xor_eight_add q 3 0 4 (by omega) (by omega)
    simpa using this
  · apply c4c1b_reach_dx_1 (hx_half + hx_half) n (8 * q + 7)
      (6 * (hx_half + hx_half) * q + (5 * (hx_half + hx_half) + 2))
      ((n - (6 * (hx_half + hx_half) * q + (5 * (hx_half + hx_half) + 2)) - (hx_half + hx_half - 2)) / 2)
      hx4 (by omega) (by omega) (by omega)
    rw [c4c1b_f_shift _ q (5 * (hx_half + hx_half) + 2) hx (by omega),
        c4c1b_f_eq_c _ (5 * (hx_half + hx_half) + 2) (by omega) (by omega),
        c4c1b_c_block5 _ (5 * (hx_half + hx_half) + 2) hxe' hx (by omega) (by omega)]
    omega

private lemma c4c1b_reach (x n v : ℕ) (hxe : Even x) (hx4 : 4 ≤ x) (hn : 1 ≤ n)
    (hv : v < c4c1b_f x n) :
    ∃ d ∈ ({1, x} : Set ℕ), ∃ piles : Fin (d + 1) → ℕ,
      (∀ i, 1 ≤ piles i) ∧
      (Finset.univ : Finset (Fin (d + 1))).sum piles = n ∧
      (List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0 = v := by
  have hx : 0 < x := by omega
  have hxe2 : x % 2 = 0 := by rcases hxe with ⟨m, rfl⟩; omega
  set Q := (n - 1) / (6 * x) with hQ_def
  set r := (n - 1) % (6 * x) + 1 with hr_def
  have hnr : n = 6 * x * Q + r := by
    have := Nat.div_add_mod (n - 1) (6 * x)
    rw [← hQ_def] at this
    omega
  have hr1 : 1 ≤ r := by omega
  have hr6 : r ≤ 6 * x := by
    have := Nat.mod_lt (n - 1) (show 0 < 6 * x by omega)
    omega
  have hfn : c4c1b_f x n = 8 * Q + c4c1b_c x r := by
    unfold c4c1b_f
    rw [← hQ_def, ← hr_def]
  set q := v / 8 with hq_def
  set c := v % 8 with hc_def
  have hv_eq : v = 8 * q + c := by omega
  have hc8 : c < 8 := Nat.mod_lt v (by omega)
  clear_value Q r q c
  clear hQ_def hr_def hq_def hc_def
  rw [hv_eq]
  by_cases hqlt : q < Q
  · have hmul : 6 * x * q + 6 * x ≤ 6 * x * Q := by
      have h1 : q + 1 ≤ Q := hqlt
      have h2 : 6 * x * (q + 1) ≤ 6 * x * Q := Nat.mul_le_mul_left (6 * x) h1
      have h3 : 6 * x * (q + 1) = 6 * x * q + 6 * x := by ring
      omega
    have hge : 6 * x * q + 6 * x + 1 ≤ n := by omega
    have hge_even : n % 2 = 0 → 6 * x * q + 6 * x + 2 ≤ n := by
      intro hpe
      have hevQ : 6 * x * Q = 2 * (3 * x * Q) := by ring
      omega
    apply c4c1b_reach_dx_seed x n q c hxe hx4 hc8
    rcases Nat.mod_two_eq_zero_or_one n with hpe | hpo
    · have hge2 := hge_even hpe
      interval_cases c
      · left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
      · right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
      · right; right; left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
      · right; right; right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
      · right; right; right; right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
      · right; right; right; right; right; left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
      · right; right; right; right; right; right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
      · right; right; right; right; right; right; right; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
    · interval_cases c
      · left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
      · right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
      · right; right; left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
      · right; right; right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
      · right; right; right; right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
      · right; right; right; right; right; left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
      · right; right; right; right; right; right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
      · right; right; right; right; right; right; right; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
  · have hqeq : q = Q := by
      have := c4c1b_c_lt_eight x r
      omega
    rw [hqeq]
    have hclt : c < c4c1b_c x r := by omega
    have hevQ : 6 * x * Q = 2 * (3 * x * Q) := by ring
    by_cases hr_b0 : r ≤ x
    · have hcr := c4c1b_c_block0 x r hx hr1 hr_b0
      have hc0 : c = 0 := by omega
      have hreven : r % 2 = 0 := by omega
      rw [hc0]
      apply c4c1b_reach_d1 x n (8 * Q + 0) (6 * x * Q + 1) (r - 1) (by omega) (by omega) (by omega)
      rw [c4c1b_f_shift x Q 1 hx le_rfl, c4c1b_f_eq_c x 1 le_rfl (by omega),
          c4c1b_c_block0 x 1 hx le_rfl (by omega),
          c4c1b_f_eq_c x (r - 1) (by omega) (by omega),
          c4c1b_c_block0 x (r - 1) hx (by omega) (by omega)]
      have : (r - 1 - 1) % 2 = 0 := by omega
      simp [this]
    · by_cases hr_b1 : r ≤ 2 * x
      · have hcr := c4c1b_c_block1 x r hxe hx (by omega) hr_b1
        by_cases hrodd : r % 2 = 1
        · have hclt2 : c < 2 := by omega
          interval_cases c
          · apply c4c1b_reach_dx_seed x n Q 0 hxe hx4 (by omega); left; exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
          · apply c4c1b_reach_d1 x n (8 * Q + 1) (6 * x * Q + x) (r - x) (by omega) (by omega) (by omega)
            rw [c4c1b_f_shift x Q x hx (by omega), c4c1b_f_eq_c x x (by omega) (by omega),
                c4c1b_c_block0 x x hx (by omega) le_rfl,
                c4c1b_f_eq_c x (r - x) (by omega) (by omega),
                c4c1b_c_block0 x (r - x) hx (by omega) (by omega)]
            rcases hxe with ⟨m, rfl⟩
            have h1 : (m + m - 1) % 2 = 1 := by omega
            have h2 : (r - (m + m) - 1) % 2 = 0 := by omega
            rw [h1, h2]
            simp
        · have hclt3 : c < 3 := by omega
          interval_cases c
          · apply c4c1b_reach_d1 x n (8 * Q + 0) (6 * x * Q + r / 2) (r / 2) (by omega) (by omega) (by omega)
            rw [c4c1b_f_shift x Q (r / 2) hx (by omega)]
            have hlt8 : c4c1b_f x (r / 2) < 8 := by
              rw [c4c1b_f_eq_c x (r / 2) (by omega) (by omega)]
              exact c4c1b_c_lt_eight x (r / 2)
            have := c4c1b_xor_eight_add Q (c4c1b_f x (r / 2)) 0 (c4c1b_f x (r / 2)) hlt8 hlt8
            simpa using this
          · apply c4c1b_reach_dx_seed x n Q 1 hxe hx4 (by omega); right; left; exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
          · apply c4c1b_reach_d1 x n (8 * Q + 2) (6 * x * Q + 1) (r - 1) (by omega) (by omega) (by omega)
            rw [c4c1b_f_shift x Q 1 hx le_rfl, c4c1b_f_eq_c x 1 le_rfl (by omega),
                c4c1b_c_block0 x 1 hx le_rfl (by omega),
                c4c1b_f_eq_c x (r - 1) (by omega) (by omega),
                c4c1b_c_block1 x (r - 1) hxe hx (by omega) (by omega)]
            have h1 : (r - 1 - 1) % 2 = 0 := by omega
            rw [h1]
            have := c4c1b_xor_eight_add Q 0 0 2 (by omega) (by omega)
            simpa using this
      · by_cases hr_b2z : r = 2 * x + 1
        · have hcr : c4c1b_c x r = 1 := by rw [hr_b2z]; exact c4c1b_c_block2_zero x hx
          have hc0 : c = 0 := by omega
          rw [hc0]
          apply c4c1b_reach_dx_seed x n Q 0 hxe hx4 (by omega)
          left; exact ⟨rfl, Or.inl ⟨by rcases hxe with ⟨m, rfl⟩; omega, by omega⟩⟩
        · by_cases hr_b2 : r ≤ 3 * x
          · have hcr := c4c1b_c_block2_pos x r hxe hx (by omega) hr_b2
            by_cases hreven : r % 2 = 0
            · have hclt4 : c < 4 := by omega
              interval_cases c
              · apply c4c1b_reach_d1 x n (8 * Q + 0) (6 * x * Q + r / 2) (r / 2) (by omega) (by omega) (by omega)
                rw [c4c1b_f_shift x Q (r / 2) hx (by omega)]
                have hlt8 : c4c1b_f x (r / 2) < 8 := by
                  rw [c4c1b_f_eq_c x (r / 2) (by omega) (by omega)]
                  exact c4c1b_c_lt_eight x (r / 2)
                have := c4c1b_xor_eight_add Q (c4c1b_f x (r / 2)) 0 (c4c1b_f x (r / 2)) hlt8 hlt8
                simpa using this
              · apply c4c1b_reach_dx_seed x n Q 1 hxe hx4 (by omega); right; left; exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
              · apply c4c1b_reach_d1 x n (8 * Q + 2) (6 * x * Q + x) (r - x) (by omega) (by omega) (by omega)
                rw [c4c1b_f_shift x Q x hx (by omega), c4c1b_f_eq_c x x (by omega) (by omega),
                    c4c1b_c_block0 x x hx (by omega) le_rfl,
                    c4c1b_f_eq_c x (r - x) (by omega) (by omega),
                    c4c1b_c_block1 x (r - x) hxe hx (by omega) (by omega)]
                rcases hxe with ⟨m, rfl⟩
                have h1 : (m + m - 1) % 2 = 1 := by omega
                have h2 : (r - (m + m) - 1) % 2 = 1 := by omega
                rw [h1, h2]
                have := c4c1b_xor_eight_add Q 1 0 3 (by omega) (by omega)
                simpa using this
              · apply c4c1b_reach_dx_seed x n Q 3 hxe hx4 (by omega); right; right; right; left; exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
            · have hclt5 : c < 5 := by omega
              interval_cases c
              · apply c4c1b_reach_dx_seed x n Q 0 hxe hx4 (by omega); left; exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
              · apply c4c1b_reach_d1 x n (8 * Q + 1) (6 * x * Q + (x + 1)) (r - (x + 1))
                  (by omega) (by omega) (by omega)
                rw [c4c1b_f_shift x Q (x + 1) hx (by omega),
                    c4c1b_f_eq_c x (x + 1) (by omega) (by omega),
                    c4c1b_c_block1 x (x + 1) hxe hx (by omega) (by omega),
                    c4c1b_f_eq_c x (r - (x + 1)) (by omega) (by omega),
                    c4c1b_c_block1 x (r - (x + 1)) hxe hx (by omega) (by omega)]
                rcases hxe with ⟨m, rfl⟩
                have h1 : (m + m + 1 - 1) % 2 = 0 := by omega
                have h2 : (r - (m + m + 1) - 1) % 2 = 1 := by omega
                rw [h1, h2]
                have := c4c1b_xor_eight_add Q 2 0 3 (by omega) (by omega)
                simpa using this
              · apply c4c1b_reach_dx_seed x n Q 2 hxe hx4 (by omega); right; right; left; exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
              · apply c4c1b_reach_d1 x n (8 * Q + 3) (6 * x * Q + (x - 1)) (r - (x - 1))
                  (by omega) (by omega) (by omega)
                rw [c4c1b_f_shift x Q (x - 1) hx (by omega),
                    c4c1b_f_eq_c x (x - 1) (by omega) (by omega),
                    c4c1b_c_block0 x (x - 1) hx (by omega) (by omega),
                    c4c1b_f_eq_c x (r - (x - 1)) (by omega) (by omega),
                    c4c1b_c_block1 x (r - (x - 1)) hxe hx (by omega) (by omega)]
                rcases hxe with ⟨m, rfl⟩
                have h1 : (m + m - 1 - 1) % 2 = 0 := by omega
                have h2 : (r - (m + m - 1) - 1) % 2 = 1 := by omega
                rw [h1, h2]
                have := c4c1b_xor_eight_add Q 0 0 3 (by omega) (by omega)
                simpa using this
              · apply c4c1b_reach_d1 x n (8 * Q + 4) (6 * x * Q + 1) (r - 1)
                  (by omega) (by omega) (by omega)
                rw [c4c1b_f_shift x Q 1 hx le_rfl,
                    c4c1b_f_eq_c x 1 le_rfl (by omega),
                    c4c1b_c_block0 x 1 hx le_rfl (by omega),
                    c4c1b_f_eq_c x (r - 1) (by omega) (by omega),
                    c4c1b_c_block2_pos x (r - 1) hxe hx (by omega) (by omega)]
                have h1 : (r - 1 - 1) % 2 = 1 := by omega
                rw [h1]
                have := c4c1b_xor_eight_add Q 0 0 4 (by omega) (by omega)
                simpa using this
          · by_cases hr_b3 : r ≤ 4 * x
            · have hcr := c4c1b_c_block3 x r hxe hx (by omega) hr_b3
              apply c4c1b_reach_dx_seed x n Q c hxe hx4 hc8
              rcases Nat.mod_two_eq_zero_or_one n with hpe | hpo
              · have hclt2 : c < 2 := by omega
                interval_cases c
                · left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
                · right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
              · have hclt3 : c < 3 := by omega
                interval_cases c
                · left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
                · right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
                · right; right; left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
            · by_cases hr_b4 : r ≤ 5 * x
              · have hcr := c4c1b_c_block4 x r hxe hx (by omega) hr_b4
                apply c4c1b_reach_dx_seed x n Q c hxe hx4 hc8
                rcases Nat.mod_two_eq_zero_or_one n with hpe | hpo
                · have hclt5 : c < 5 := by omega
                  interval_cases c
                  · left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
                  · right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
                  · right; right; left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
                  · right; right; right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
                  · right; right; right; right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
                · have hclt4 : c < 4 := by omega
                  interval_cases c
                  · left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
                  · right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
                  · right; right; left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
                  · right; right; right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
              · have hcr := c4c1b_c_block5 x r hxe hx (by omega) hr6
                apply c4c1b_reach_dx_seed x n Q c hxe hx4 hc8
                rcases Nat.mod_two_eq_zero_or_one n with hpe | hpo
                · have hclt7 : c < 7 := by omega
                  interval_cases c
                  · left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
                  · right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
                  · right; right; left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
                  · right; right; right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
                  · right; right; right; right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
                  · right; right; right; right; right; left; exact ⟨rfl, Or.inr ⟨hpe, by omega⟩⟩
                  · right; right; right; right; right; right; left; exact ⟨rfl, Or.inl ⟨hpe, by omega⟩⟩
                · have hclt6 : c < 6 := by omega
                  interval_cases c
                  · left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
                  · right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
                  · right; right; left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩
                  · right; right; right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
                  · right; right; right; right; left; exact ⟨rfl, Or.inr ⟨hpo, by omega⟩⟩
                  · right; right; right; right; right; left; exact ⟨rfl, Or.inl ⟨hpo, by omega⟩⟩

private lemma c4c1b_G_eq_f (x : ℕ) (hxe : Even x) (hx4 : 4 ≤ x) (C : Set ℕ)
    (h1C : 1 ∈ C) (hxC : x ∈ C)
    (hC : ∀ d ∈ C, d = 1 ∨ (Even d ∧ x ≤ d) ∨ (Odd d ∧ 3 * x < d)) :
    ∀ n : ℕ, 1 ≤ n →
      Nat.strongRecOn (motive := fun _ => ℕ) n (fun size previous =>
        sInf ({g : ℕ | ∃ d ∈ C, ∃ piles : Fin (d + 1) → ℕ,
          (∀ i, 1 ≤ piles i) ∧
          (Finset.univ : Finset (Fin (d + 1))).sum piles = size ∧
          g = (List.ofFn fun i =>
            if smaller : piles i < size then previous (piles i) smaller else 0).foldr Nat.xor 0}ᶜ)) =
      c4c1b_f x n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [Nat.strongRecOn, WellFounded.fix_eq]
    let S : Set ℕ := {g : ℕ | ∃ d ∈ C, ∃ piles : Fin (d + 1) → ℕ,
      (∀ i, 1 ≤ piles i) ∧
      (Finset.univ : Finset (Fin (d + 1))).sum piles = n ∧
      g = (List.ofFn fun i =>
        if smaller : piles i < n then
          Nat.strongRecOn (motive := fun _ => ℕ) (piles i) (fun size previous =>
            sInf ({g : ℕ | ∃ d ∈ C, ∃ piles : Fin (d + 1) → ℕ,
              (∀ i, 1 ≤ piles i) ∧
              (Finset.univ : Finset (Fin (d + 1))).sum piles = size ∧
              g = (List.ofFn fun i =>
                if smaller : piles i < size then previous (piles i) smaller else 0).foldr Nat.xor 0}ᶜ))
        else 0).foldr Nat.xor 0}
    change sInf Sᶜ = c4c1b_f x n
    have hS_eq : S = {g : ℕ | ∃ d ∈ C, ∃ piles : Fin (d + 1) → ℕ,
        (∀ i, 1 ≤ piles i) ∧
        (Finset.univ : Finset (Fin (d + 1))).sum piles = n ∧
        g = (List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0} := by
      ext g
      simp only [S, Set.mem_setOf_eq]
      constructor <;> (
        rintro ⟨d, hdC, piles, hp, hsum, rfl⟩
        refine ⟨d, hdC, piles, hp, hsum, ?_⟩
        have hd1 : 1 ≤ d := by
          rcases hC d hdC with rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        congr 1
        apply List.ofFn_inj.mpr
        funext i
        have hlt : piles i < n := by
          have := c4c1b_sum_ge_one_part piles hp i
          omega
        simp only [hlt, ↓reduceDIte]
        first | exact ih (piles i) hlt (hp i) | exact (ih (piles i) hlt (hp i)).symm)
    rw [hS_eq]
    have hnotmem : c4c1b_f x n ∉ {g : ℕ | ∃ d ∈ C, ∃ piles : Fin (d + 1) → ℕ,
        (∀ i, 1 ≤ piles i) ∧
        (Finset.univ : Finset (Fin (d + 1))).sum piles = n ∧
        g = (List.ofFn fun i => c4c1b_f x (piles i)).foldr Nat.xor 0} := by
      rintro ⟨d, hdC, piles, hp, hsum, hxor⟩
      exact c4c1b_no_hit x n d hxe hx4 hn (hC d hdC) piles hp hsum hxor.symm
    apply le_antisymm
    · exact Nat.sInf_le hnotmem
    · apply le_csInf ⟨c4c1b_f x n, hnotmem⟩
      intro w hw
      by_contra hlt
      push_neg at hlt
      rcases c4c1b_reach x n w hxe hx4 hn hlt with ⟨d, hd, piles, hp, hsum, hxor⟩
      have hdC : d ∈ C := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
        rcases hd with rfl | rfl
        · exact h1C
        · exact hxC
      exact hw ⟨d, hdC, piles, hp, hsum, hxor.symm⟩

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro X Y hXne hYne hX hY h3xy n hn
  set x := sInf X
  set y := sInf Y
  have hxX : x ∈ X := Nat.sInf_mem hXne
  have hyY : y ∈ Y := Nat.sInf_mem hYne
  have hxe : Even x := (hX x hxX).1
  have hx4 : 4 ≤ x := (hX x hxX).2
  have hC1 : ∀ d ∈ (({1} : Set ℕ) ∪ X ∪ Y), d = 1 ∨ (Even d ∧ x ≤ d) ∨ (Odd d ∧ 3 * x < d) := by
    intro d hd
    rcases hd with (hd1 | hdX) | hdY
    · left; exact Set.mem_singleton_iff.mp hd1
    · right; left; exact ⟨(hX d hdX).1, Nat.sInf_le hdX⟩
    · right; right
      have hy_le : y ≤ d := Nat.sInf_le hdY
      exact ⟨(hY d hdY).1, by omega⟩
  have hC2 : ∀ d ∈ ({1, x} : Set ℕ), d = 1 ∨ (Even d ∧ x ≤ d) ∨ (Odd d ∧ 3 * x < d) := by
    intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · left; rfl
    · right; left; exact ⟨hxe, le_rfl⟩
  rw [c4c1b_G_eq_f x hxe hx4 (({1} : Set ℕ) ∪ X ∪ Y) (by simp) (by simp [hxX]) hC1 n hn,
      c4c1b_G_eq_f x hxe hx4 ({1, x} : Set ℕ) (by simp) (by simp) hC2 n hn]
