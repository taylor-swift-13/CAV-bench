float p004_mean_absolute_deviation(float* numbers, int numbers_size)
/*@ Require
      numbers != 0 &&
      0 < numbers_size
    Ensure
      numbers == numbers@pre &&
      numbers_size == numbers_size@pre
*/
{
    float sum = 0.0f;
    float avg;
    float diff;
    float msum = 0.0f;
    int i = 0;

    for (i = 0; i < numbers_size; i++) {
        sum += numbers[i];
    }
    avg = sum / (float)numbers_size;
    for (i = 0; i < numbers_size; i++) {
        diff = numbers[i] - avg;
        if (diff < 0.0f) {
            diff = -diff;
        }
        msum += diff;
    }
    return msum / (float)numbers_size;
}
