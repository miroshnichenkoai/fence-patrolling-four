Four agents move on a fence, the segment [0, 43.6875]. Their top speeds are A 3, B 3, C 35, D 45 (length per unit of time).
The table lists, for each agent, the moments (tick, position) where its motion changes. 8400 ticks are one unit of time. Between two listed
moments the agent moves at constant speed. The motion repeats with period 36120 ticks: the last listed moment is the first one, one period later.

|Agent|Moments|
|---|---|
|A|(0, 0) (4200, 1.5) (8400, 0) (9380, 0) (17255, 2.8125) (18305, 2.8125) (26180, 0) (27720, 0) (31920, 1.5) (36120, 0)|
|B|(280, 40.875) (8155, 43.6875) (10675, 43.6875) (14875, 42.1875) (19075, 43.6875) (23275, 42.1875) (27475, 43.6875) (35350, 40.875) (36400, 40.875)|
|C|(280, 1.5) (4330, 18.375) (4406, 18.375) (8498, 1.325) (18305, 42.1875) (18535, 42.1875) (22585, 25.3125) (26635, 42.1875) (36400, 1.5)|
|D|(-245, 43.6875) (4480, 18.375) (9205, 43.6875) (9625, 43.6875) (17780, 0) (22505, 25.3125) (27230, 0) (27720, 0) (35875, 43.6875)|

Write your own program in exact rational arithmetic (Python standard library only) and answer:
1. Does any agent exceed its top speed or leave the segment?
2. For every point x of the segment, consider all visits of all agents over all time. What is the supremum over x of the longest time between
   two consecutive visits to x, in units of time? Do not sample points: use exact breakpoints, and explain why your method covers every real x.
3. Is every point x visited in every window [T - 1, T) for all real T?
4. Change the length to 43.6876 by hand: is the added part visited?
Work only in the current directory. Do not search the web. Answer in at most 300 words and give the exact value for question 2.
